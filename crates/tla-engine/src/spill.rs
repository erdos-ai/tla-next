//! Breadth-first search expands states in discovery order, letting the queue and trace share disk pages.

use std::borrow::Cow;
use std::collections::hash_map::RandomState;
use std::fs::{File, OpenOptions};
use std::hash::{BuildHasher, Hasher};
use std::io::{self, ErrorKind, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, PoisonError};

pub use tla_live::{SPILL_BYTES, SpillTo};
use tla_values::Id;

const PAGE_BYTES: usize = 1 << 20;
pub trait Word: Copy {
    fn encode_into(values: &[Self], out: &mut Vec<u8>);
    fn decode(bytes: &[u8]) -> Vec<Self>;
}

macro_rules! word {
    ($ty:ty) => {
        impl Word for $ty {
            fn encode_into(values: &[Self], out: &mut Vec<u8>) {
                out.clear();
                out.reserve(values.len() * size_of::<Self>());
                for value in values {
                    out.extend_from_slice(&value.to_le_bytes());
                }
            }

            fn decode(bytes: &[u8]) -> Vec<Self> {
                bytes
                    .as_chunks::<{ size_of::<Self>() }>()
                    .0
                    .iter()
                    .map(|&v| Self::from_le_bytes(v))
                    .collect()
            }
        }
    };
}

word!(u32);
word!(i32);
word!(u64);

pub struct Values<T = Id> {
    width: usize,
    storage: Storage<T>,
}

enum Storage<T> {
    Memory {
        ids: Vec<T>,
        spill_at: usize,
        spill_to: Option<PathBuf>,
    },
    Disk(Box<Pages<T>>),
}

impl<T: Word> Values<T> {
    pub fn new(width: usize, spill: Option<&SpillTo>) -> Self {
        let spill = spill.filter(|_| cfg!(not(target_arch = "wasm32")));
        Self {
            width,
            storage: Storage::Memory {
                ids: Vec::new(),
                spill_at: spill.map_or(usize::MAX, |spill| {
                    spill.states.map_or(SPILL_BYTES / size_of::<T>(), |states| {
                        states.saturating_mul(width)
                    })
                }),
                spill_to: spill.map(|spill| spill.directory.clone()),
            },
        }
    }

    pub fn from_ids(width: usize, ids: Vec<T>) -> Self {
        Self {
            width,
            storage: Storage::Memory {
                ids,
                spill_at: usize::MAX,
                spill_to: None,
            },
        }
    }

    pub fn is_spilled(&self) -> bool {
        matches!(self.storage, Storage::Disk(_))
    }

    pub(crate) fn fits(&self, count: usize) -> bool {
        matches!(self.storage, Storage::Memory { spill_at, .. } if count.saturating_mul(self.width) <= spill_at)
    }

    #[cfg(test)]
    fn resident_pages(&self) -> usize {
        match &self.storage {
            Storage::Memory { .. } => 0,
            Storage::Disk(pages) => {
                usize::from(!pages.head.is_empty()) + usize::from(!pages.tail.is_empty())
            }
        }
    }

    pub fn memory(&self) -> &Vec<T> {
        match &self.storage {
            Storage::Memory { ids, .. } => ids,
            Storage::Disk(_) => panic!("states on disk where the search keeps them in memory"),
        }
    }

    pub fn memory_mut(&mut self) -> &mut Vec<T> {
        match &mut self.storage {
            Storage::Memory { ids, .. } => ids,
            Storage::Disk(_) => panic!("states on disk where the search keeps them in memory"),
        }
    }

    pub(crate) fn len(&self) -> usize {
        debug_assert_eq!(self.width, 1);
        match &self.storage {
            Storage::Memory { ids, .. } => ids.len(),
            Storage::Disk(pages) => pages.len(),
        }
    }

    pub fn push(&mut self, state: &[T]) {
        debug_assert_eq!(state.len(), self.width);
        match &mut self.storage {
            Storage::Memory { ids, spill_at, .. } => {
                ids.extend_from_slice(state);
                if ids.len() > *spill_at {
                    self.spill();
                }
            }
            Storage::Disk(pages) => pages.push(state),
        }
    }

    pub fn truncate(&mut self, count: usize) {
        let length = count * self.width;
        match &mut self.storage {
            Storage::Memory { ids, .. } => ids.truncate(length),
            Storage::Disk(pages) => pages.truncate(length),
        }
    }

    pub fn read(&self, index: usize) -> Cow<'_, [T]> {
        self.range(index..index + 1)
    }

    pub(crate) fn get(&self, index: usize) -> T {
        debug_assert_eq!(self.width, 1);
        match &self.storage {
            Storage::Memory { ids, .. } => ids[index],
            Storage::Disk(pages) => pages.read(index..index + 1)[0],
        }
    }

    pub(crate) fn set(&mut self, index: usize, value: T) {
        debug_assert_eq!(self.width, 1);
        match &mut self.storage {
            Storage::Memory { ids, .. } => ids[index] = value,
            Storage::Disk(pages) => pages.set(index, value),
        }
    }

    pub(crate) fn range(&self, rows: std::ops::Range<usize>) -> Cow<'_, [T]> {
        let range = rows.start * self.width..rows.end * self.width;
        match &self.storage {
            Storage::Memory { ids, .. } => Cow::Borrowed(&ids[range]),
            Storage::Disk(pages) => pages.read(range),
        }
    }

    pub fn expand(&mut self, index: usize, state: &mut Vec<T>) {
        let at = index * self.width;
        state.clear();
        match &mut self.storage {
            Storage::Memory { ids, .. } => state.extend_from_slice(&ids[at..at + self.width]),
            Storage::Disk(pages) => {
                if at < pages.written && !pages.in_head(at) {
                    let start = at / pages.page * pages.page;
                    pages.head = pages.read_file(start, pages.page);
                    pages.head_start = start;
                }
                state.extend_from_slice(&pages.read(at..at + self.width));
            }
        }
    }

    pub fn all(&self, count: usize) -> Cow<'_, [T]> {
        self.range(0..count)
    }

    pub(crate) fn for_chunks(
        &self,
        count: usize,
        mut write: impl FnMut(&[T]) -> io::Result<()>,
    ) -> io::Result<()> {
        match &self.storage {
            Storage::Memory { ids, .. } => write(&ids[..count * self.width]),
            Storage::Disk(pages) => {
                let end = count * self.width;
                for at in (0..end).step_by(pages.page) {
                    write(&pages.read(at..(at + pages.page).min(end)))?;
                }
                Ok(())
            }
        }
    }

    fn spill(&mut self) {
        let Storage::Memory {
            ids,
            spill_to: Some(directory),
            spill_at,
        } = &mut self.storage
        else {
            return;
        };
        let Ok((file, path)) = create(directory, "states") else {
            *spill_at = usize::MAX;
            return;
        };
        let page = (PAGE_BYTES / size_of::<T>() / self.width)
            .min(ids.len() / self.width / 4)
            .max(1)
            * self.width;
        let written = (ids.len() - 1) / page * page;
        let mut pages = Pages {
            page,
            head_start: 0,
            head: Vec::new(),
            tail: Vec::with_capacity(page),
            written: 0,
            is_failed: false,
            file: Mutex::new(PageFile::new(file)),
            path: Removed(path),
        };
        for chunk in ids[..written].chunks(page) {
            if pages.write(pages.written, chunk).is_err() {
                *spill_at = usize::MAX;
                return;
            }
            pages.written += chunk.len();
        }
        pages.tail.extend_from_slice(&ids[written..]);
        self.storage = Storage::Disk(Box::new(pages));
    }
}

struct Pages<T> {
    page: usize,
    head_start: usize,
    head: Vec<T>,
    tail: Vec<T>,
    written: usize,
    is_failed: bool,
    file: Mutex<PageFile>,
    // Windows requires the file to close before removal. Field drop order ensures that.
    path: Removed,
}

struct PageFile {
    file: File,
    position: Option<u64>,
    bytes: Vec<u8>,
}

impl PageFile {
    fn new(file: File) -> Self {
        Self {
            file,
            position: Some(0),
            bytes: Vec::new(),
        }
    }

    fn seek_to(&mut self, offset: u64) -> io::Result<()> {
        if self.position.take() != Some(offset) {
            self.file.seek(SeekFrom::Start(offset))?;
        }
        Ok(())
    }

    fn write_words<T: Word>(&mut self, offset: u64, values: &[T]) -> io::Result<()> {
        self.seek_to(offset)?;
        T::encode_into(values, &mut self.bytes);
        self.file.write_all(&self.bytes)?;
        self.position = Some(offset + self.bytes.len() as u64);
        Ok(())
    }

    fn read_words<T: Word>(&mut self, offset: u64, length: usize) -> io::Result<Vec<T>> {
        self.seek_to(offset)?;
        let size = length * size_of::<T>();
        self.bytes.resize(size, 0);
        self.file.read_exact(&mut self.bytes)?;
        self.position = Some(offset + size as u64);
        Ok(T::decode(&self.bytes))
    }
}

pub(crate) struct Removed(pub(crate) PathBuf);

impl Drop for Removed {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

impl<T: Word> Pages<T> {
    fn len(&self) -> usize {
        self.written + self.tail.len()
    }

    fn push(&mut self, state: &[T]) {
        if self.tail.len() == self.page && !self.is_failed {
            let mut tail = std::mem::take(&mut self.tail);
            if self.write(self.written, &tail).is_ok() {
                self.written += tail.len();
                tail.clear();
            } else {
                self.is_failed = true;
            }
            self.tail = tail;
        }
        self.tail.extend_from_slice(state);
    }

    fn truncate(&mut self, length: usize) {
        if length < self.written {
            let start = length / self.page * self.page;
            self.tail = self.read_file(start, length - start);
            self.written = start;
            self.is_failed = false;
        } else {
            self.tail.truncate(length - self.written);
        }
        if self.head_start >= self.written {
            self.head.clear();
        }
    }

    fn in_head(&self, at: usize) -> bool {
        (self.head_start..self.head_start + self.head.len()).contains(&at)
    }

    fn read(&self, range: std::ops::Range<usize>) -> Cow<'_, [T]> {
        assert!(range.end <= self.len());
        if range.start >= self.written {
            return Cow::Borrowed(&self.tail[range.start - self.written..range.end - self.written]);
        }
        if self.in_head(range.start) && range.end <= self.head_start + self.head.len() {
            return Cow::Borrowed(
                &self.head[range.start - self.head_start..range.end - self.head_start],
            );
        }
        let on_disk = range.end.min(self.written) - range.start;
        let mut values = self.read_file(range.start, on_disk);
        if range.end > self.written {
            values.extend_from_slice(&self.tail[..range.end - self.written]);
        }
        Cow::Owned(values)
    }

    fn set(&mut self, index: usize, value: T) {
        if index >= self.written {
            self.tail[index - self.written] = value;
        } else {
            self.write(index, &[value]).expect("writing a trace parent");
            if self.in_head(index) {
                self.head[index - self.head_start] = value;
            }
        }
    }

    fn write(&mut self, at: usize, values: &[T]) -> io::Result<()> {
        let file = self.file.get_mut().unwrap_or_else(PoisonError::into_inner);
        file.write_words(at as u64 * size_of::<T>() as u64, values)
    }

    fn read_file(&self, at: usize, length: usize) -> Vec<T> {
        let mut file = self.file.lock().unwrap_or_else(PoisonError::into_inner);
        file.read_words(at as u64 * size_of::<T>() as u64, length)
            .unwrap_or_else(|error| {
                panic!(
                    "reading the states back from {}: {error}",
                    self.path.0.display()
                )
            })
    }
}

pub(crate) fn create(directory: &Path, extension: &str) -> io::Result<(File, PathBuf)> {
    let mut name = RandomState::new().build_hasher().finish();
    loop {
        let path = directory.join(format!("tla-next-{name:016x}.{extension}"));
        match OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&path)
        {
            Ok(file) => return Ok((file, path)),
            Err(error) if error.kind() == ErrorKind::AlreadyExists => name = name.wrapping_add(1),
            Err(error) => return Err(error),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn directory(name: &str) -> PathBuf {
        let directory =
            std::env::temp_dir().join(format!("tla-next-spill-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).expect("a directory");
        directory
    }

    fn state(index: usize) -> [Id; 3] {
        let index = index as Id;
        [index, index * 7 + 1, u32::MAX - index]
    }

    fn files(directory: &Path) -> usize {
        std::fs::read_dir(directory).expect("a directory").count()
    }

    #[test]
    fn keeps_the_states_in_memory_up_to_the_threshold() {
        let directory = directory("memory");
        let spill = SpillTo {
            directory: directory.clone(),
            states: Some(40),
        };
        let mut values = Values::new(3, Some(&spill));
        for index in 0..40 {
            values.push(&state(index));
        }
        assert!(!values.is_spilled());
        assert_eq!(files(&directory), 0);
        values.push(&state(40));
        assert!(values.is_spilled());
        assert_eq!(files(&directory), 1);
        drop(values);
        assert_eq!(files(&directory), 0);
        std::fs::remove_dir_all(directory).expect("removed");
    }

    #[test]
    fn reads_back_every_state_as_the_search_expands_and_adds() {
        let directory = directory("search");
        let spill = SpillTo {
            directory: directory.clone(),
            states: Some(16),
        };
        let mut values = Values::new(3, Some(&spill));
        values.push(&state(0));
        let mut count = 1;
        let mut current = Vec::new();
        let mut expanding = 0;
        while count < 2_000 {
            values.expand(expanding, &mut current);
            assert_eq!(current, state(expanding), "state {expanding}");
            for _ in 0..3 {
                values.push(&state(count));
                count += 1;
            }
            expanding += 1;
            assert!(values.resident_pages() <= 2, "after state {expanding}");
            if expanding % 97 == 0 {
                for index in (0..count).step_by(13) {
                    assert_eq!(*values.read(index), state(index), "state {index}");
                }
            }
        }
        assert!(values.is_spilled());
        let all: Vec<Id> = (0..count).flat_map(state).collect();
        assert_eq!(*values.all(count), all[..]);
        assert_eq!(*values.all(1_001), all[..1_001 * 3]);
        drop(values);
        assert_eq!(files(&directory), 0);
        std::fs::remove_dir_all(directory).expect("removed");
    }

    #[test]
    fn adds_again_after_dropping_the_last_states() {
        let directory = directory("truncate");
        let spill = SpillTo {
            directory: directory.clone(),
            states: Some(8),
        };
        let mut values = Values::new(3, Some(&spill));
        for index in 0..100 {
            values.push(&state(index));
        }
        let mut current = Vec::new();
        values.expand(50, &mut current);
        for count in [97, 90, 61] {
            values.truncate(count);
            for index in count..count + 5 {
                values.push(&[7, 7, index as Id]);
            }
            for index in 0..count {
                assert_eq!(*values.read(index), state(index), "state {index}");
            }
            for index in count..count + 5 {
                assert_eq!(*values.read(index), [7, 7, index as Id]);
            }
            values.truncate(count + 5);
            values.truncate(count);
            for index in count..count + 5 {
                values.push(&state(index));
            }
        }
        let all: Vec<Id> = (0..66).flat_map(state).collect();
        assert_eq!(*values.all(66), all[..]);
        std::fs::remove_dir_all(directory).expect("removed");
    }

    #[test]
    fn keeps_the_states_in_memory_where_it_cant_make_the_file() {
        let spill = SpillTo {
            directory: std::env::temp_dir().join(format!(
                "tla-next-spill-missing-{}/none",
                std::process::id()
            )),
            states: Some(4),
        };
        let mut values = Values::new(3, Some(&spill));
        for index in 0..100 {
            values.push(&state(index));
        }
        assert!(!values.is_spilled());
        assert_eq!(values.memory().len(), 300);
    }
}
