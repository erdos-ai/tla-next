//! Breadth-first search expands states in discovery order, letting the queue and trace share disk pages.

use std::borrow::Cow;
use std::collections::hash_map::RandomState;
use std::fs::{File, OpenOptions};
use std::hash::{BuildHasher, Hasher};
use std::io::{self, ErrorKind, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, PoisonError};

use tla_values::Id;

#[derive(Clone, Debug)]
pub struct SpillTo {
    /// Must point to an existing directory.
    pub directory: PathBuf,
    /// Maximum in-memory state count before spilling. `None` uses the [`SPILL_BYTES`] budget.
    pub states: Option<usize>,
}

pub const SPILL_BYTES: usize = 1 << 30;
const PAGE_BYTES: usize = 1 << 20;
const ID_BYTES: usize = size_of::<Id>();

pub struct Values {
    width: usize,
    storage: Storage,
}

enum Storage {
    Memory {
        ids: Vec<Id>,
        spill_at: usize,
        spill_to: Option<PathBuf>,
    },
    Disk(Pages),
}

impl Values {
    pub fn new(width: usize, spill: Option<&SpillTo>) -> Values {
        let spill = spill.filter(|_| cfg!(not(target_arch = "wasm32")));
        Values {
            width,
            storage: Storage::Memory {
                ids: Vec::new(),
                spill_at: spill.map_or(usize::MAX, |spill| {
                    spill.states.map_or(SPILL_BYTES / ID_BYTES, |states| {
                        states.saturating_mul(width)
                    })
                }),
                spill_to: spill.map(|spill| spill.directory.clone()),
            },
        }
    }

    pub fn from_ids(width: usize, ids: Vec<Id>) -> Values {
        Values {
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

    #[cfg(test)]
    fn resident_pages(&self) -> usize {
        match &self.storage {
            Storage::Memory { .. } => 0,
            Storage::Disk(pages) => pages.resident.iter().flatten().count(),
        }
    }

    /// Panics after values have spilled to disk.
    pub fn memory(&self) -> &Vec<Id> {
        match &self.storage {
            Storage::Memory { ids, .. } => ids,
            Storage::Disk(_) => panic!("states on disk where the search keeps them in memory"),
        }
    }

    pub fn memory_mut(&mut self) -> &mut Vec<Id> {
        match &mut self.storage {
            Storage::Memory { ids, .. } => ids,
            Storage::Disk(_) => panic!("states on disk where the search keeps them in memory"),
        }
    }

    pub fn push(&mut self, state: &[Id]) {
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
        match &mut self.storage {
            Storage::Memory { ids, .. } => ids.truncate(count * self.width),
            Storage::Disk(pages) => pages.truncate(count),
        }
    }

    pub fn read(&self, index: usize) -> Cow<'_, [Id]> {
        match &self.storage {
            Storage::Memory { ids, .. } => {
                Cow::Borrowed(&ids[index * self.width..(index + 1) * self.width])
            }
            Storage::Disk(pages) => pages.read(index),
        }
    }

    /// Pages before `index` can be evicted because breadth-first search expands states in order.
    pub fn expand(&mut self, index: usize, state: &mut Vec<Id>) {
        state.clear();
        match &mut self.storage {
            Storage::Memory { ids, .. } => {
                state.extend_from_slice(&ids[index * self.width..(index + 1) * self.width]);
            }
            Storage::Disk(pages) => pages.expand(index, state),
        }
    }

    pub fn all(&self, count: usize) -> Cow<'_, [Id]> {
        match &self.storage {
            Storage::Memory { ids, .. } => Cow::Borrowed(&ids[..count * self.width]),
            Storage::Disk(pages) => Cow::Owned(pages.all(count)),
        }
    }

    fn spill(&mut self) {
        let Storage::Memory { ids, spill_to, .. } = &mut self.storage else {
            return;
        };
        let file = spill_to.as_deref().map(create);
        let Some(Ok((file, path))) = file else {
            if let Storage::Memory { spill_at, .. } = &mut self.storage {
                *spill_at = usize::MAX;
            }
            return;
        };
        let threshold = ids.len() / self.width;
        let page = (PAGE_BYTES / ID_BYTES / self.width)
            .min(threshold / 4)
            .max(1);
        let resident: Vec<Option<Vec<Id>>> = std::mem::take(ids)
            .chunks(page * self.width)
            .map(|chunk| {
                let mut values = Vec::with_capacity(page * self.width);
                values.extend_from_slice(chunk);
                Some(values)
            })
            .collect();
        let mut pages = Pages {
            width: self.width,
            page,
            count: threshold,
            written: vec![None; resident.len()],
            resident,
            head: 0,
            end: 0,
            is_failed: false,
            file: Mutex::new(file),
            path: Removed(path),
        };
        for index in 1..pages.resident.len().saturating_sub(1) {
            pages.evict(index);
        }
        self.storage = Storage::Disk(pages);
    }
}

struct Pages {
    width: usize,
    page: usize,
    count: usize,
    resident: Vec<Option<Vec<Id>>>,
    written: Vec<Option<u64>>,
    head: usize,
    end: u64,
    is_failed: bool,
    file: Mutex<File>,
    // Windows requires the file to close before removal. Field drop order ensures that.
    path: Removed,
}

struct Removed(PathBuf);

impl Drop for Removed {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

impl Pages {
    fn tail(&self) -> usize {
        self.resident.len().saturating_sub(1)
    }

    fn push(&mut self, state: &[Id]) {
        let page = self.count / self.page;
        self.count += 1;
        if page == self.resident.len() {
            self.resident
                .push(Some(Vec::with_capacity(self.page * self.width)));
            self.written.push(None);
            if page > 0 && page - 1 != self.head {
                self.evict(page - 1);
            }
        }
        self.load(page);
        self.resident[page]
            .as_mut()
            .expect("a loaded page")
            .extend_from_slice(state);
    }

    fn truncate(&mut self, count: usize) {
        if count >= self.count {
            return;
        }
        self.count = count;
        let pages = count.div_ceil(self.page);
        self.resident.truncate(pages);
        self.written.truncate(pages);
        let kept = count % self.page;
        if kept != 0 {
            let last = pages - 1;
            self.load(last);
            self.resident[last]
                .as_mut()
                .expect("a loaded page")
                .truncate(kept * self.width);
            self.written[last] = None;
        }
        self.head = self.head.min(self.tail());
    }

    fn expand(&mut self, index: usize, state: &mut Vec<Id>) {
        assert!(index < self.count, "a state the search found");
        let page = index / self.page;
        if page != self.head {
            let tail = self.tail();
            for expanded in self.head..page {
                if expanded != tail {
                    self.evict(expanded);
                }
            }
            self.head = page;
        }
        self.load(page);
        let at = index % self.page * self.width;
        state.extend_from_slice(
            &self.resident[page].as_ref().expect("a loaded page")[at..at + self.width],
        );
    }

    fn read(&self, index: usize) -> Cow<'_, [Id]> {
        assert!(index < self.count, "a state the search found");
        let page = index / self.page;
        let at = index % self.page * self.width;
        match &self.resident[page] {
            Some(values) => Cow::Borrowed(&values[at..at + self.width]),
            None => Cow::Owned(self.read_file(page, at, self.width)),
        }
    }

    fn all(&self, count: usize) -> Vec<Id> {
        assert!(count <= self.count, "states the search found");
        let mut ids = Vec::with_capacity(count * self.width);
        for page in 0..count.div_ceil(self.page) {
            match &self.resident[page] {
                Some(values) => ids.extend_from_slice(values),
                None => ids.extend(self.read_file(page, 0, self.page * self.width)),
            }
        }
        ids.truncate(count * self.width);
        ids
    }

    fn load(&mut self, page: usize) {
        if self.resident[page].is_none() {
            self.resident[page] = Some(self.read_file(page, 0, self.page * self.width));
        }
    }

    fn evict(&mut self, page: usize) {
        if self.is_failed || self.resident[page].is_none() {
            return;
        }
        if self.written[page].is_none() {
            let values = self.resident[page].as_ref().expect("a resident page");
            debug_assert_eq!(values.len(), self.page * self.width);
            let bytes: Vec<u8> = values.iter().flat_map(|id| id.to_le_bytes()).collect();
            let file = self.file.get_mut().unwrap_or_else(PoisonError::into_inner);
            let written = file
                .seek(SeekFrom::Start(self.end))
                .and_then(|_| file.write_all(&bytes));
            if written.is_err() {
                self.is_failed = true;
                return;
            }
            self.written[page] = Some(self.end);
            self.end += bytes.len() as u64;
        }
        self.resident[page] = None;
    }

    fn read_file(&self, page: usize, at: usize, length: usize) -> Vec<Id> {
        let offset = self.written[page].expect("a page on disk") + (at * ID_BYTES) as u64;
        let mut bytes = vec![0; length * ID_BYTES];
        let mut file = self.file.lock().unwrap_or_else(PoisonError::into_inner);
        file.seek(SeekFrom::Start(offset))
            .and_then(|_| file.read_exact(&mut bytes))
            .unwrap_or_else(|error| {
                panic!(
                    "reading the states back from {}: {error}",
                    self.path.0.display()
                )
            });
        bytes
            .as_chunks::<ID_BYTES>()
            .0
            .iter()
            .map(|&id| Id::from_le_bytes(id))
            .collect()
    }
}

fn create(directory: &Path) -> io::Result<(File, PathBuf)> {
    let mut name = RandomState::new().build_hasher().finish();
    loop {
        let path = directory.join(format!("prove-it-{name:016x}.states"));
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
            std::env::temp_dir().join(format!("prove-it-spill-{name}-{}", std::process::id()));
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
                "prove-it-spill-missing-{}/none",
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
