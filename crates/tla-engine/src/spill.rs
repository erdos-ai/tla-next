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
const CHUNK_BYTES: usize = 1 << 20;
const MIN_CHUNK_ROWS: usize = 1024;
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
    Memory(Memory<T>),
    Disk(Box<Pages<T>>),
}

struct Memory<T> {
    chunks: Vec<Option<Vec<T>>>,
    rows: usize,
    fast_limit: usize,
    released_chunks: usize,
    rows_per_chunk: usize,
    shift: u32,
    mask: usize,
    spill_at: usize,
    spill_to: Option<PathBuf>,
}

impl<T> Memory<T> {
    fn new(width: usize, rows_per_chunk: usize, spill: Option<&SpillTo>) -> Self {
        debug_assert!(rows_per_chunk.is_power_of_two() && rows_per_chunk > 0);
        Self {
            chunks: Vec::new(),
            rows: 0,
            fast_limit: 0,
            released_chunks: 0,
            rows_per_chunk,
            shift: rows_per_chunk.trailing_zeros(),
            mask: rows_per_chunk - 1,
            spill_at: spill.map_or(usize::MAX, |spill| {
                spill.states.map_or(SPILL_BYTES / size_of::<T>(), |states| {
                    states.saturating_mul(width)
                })
            }),
            spill_to: spill.map(|spill| spill.directory.clone()),
        }
    }

    #[inline(always)]
    fn released_rows(&self) -> usize {
        self.released_chunks << self.shift
    }

    fn update_fast_limit(&mut self, width: usize) {
        if width == 0 {
            self.fast_limit = 0;
            return;
        }
        let chunk_idx = self.rows >> self.shift;
        if chunk_idx + 1 != self.chunks.len() {
            self.fast_limit = 0;
            return;
        }
        let Some(Some(chunk)) = self.chunks.last() else {
            self.fast_limit = 0;
            return;
        };
        let chunk_end = (chunk_idx + 1) << self.shift;
        let cap_end = (chunk_idx << self.shift) + chunk.capacity() / width;
        let spill_end = if self.spill_at == usize::MAX {
            usize::MAX
        } else {
            self.released_rows().saturating_add(self.spill_at / width)
        };
        self.fast_limit = chunk_end.min(cap_end).min(spill_end);
    }
}

pub(crate) struct RowSlices<'a, T> {
    slices: Vec<&'a mut [T]>,
    head: usize,
    width: usize,
}

impl<'a, T: Copy> RowSlices<'a, T> {
    pub(crate) fn take_front(&mut self, rows: usize) -> RowWriter<'a, T> {
        let mut remaining = rows * self.width;
        let mut slices = Vec::new();
        while remaining > 0 {
            let slice = std::mem::take(&mut self.slices[self.head]);
            if slice.len() <= remaining {
                remaining -= slice.len();
                slices.push(slice);
                self.head += 1;
            } else {
                let (front, rest) = slice.split_at_mut(remaining);
                slices.push(front);
                self.slices[self.head] = rest;
                remaining = 0;
            }
        }
        RowWriter {
            slices,
            width: self.width,
            chunk: 0,
            offset: 0,
        }
    }
}

pub(crate) struct RowWriter<'a, T> {
    slices: Vec<&'a mut [T]>,
    width: usize,
    chunk: usize,
    offset: usize,
}

impl<T: Copy> RowWriter<'_, T> {
    #[inline(always)]
    pub(crate) fn write_row(&mut self, row: &[T]) {
        debug_assert_eq!(row.len(), self.width);
        if self.width == 0 {
            return;
        }
        let dst = &mut self.slices[self.chunk];
        dst[self.offset..self.offset + self.width].copy_from_slice(row);
        self.offset += self.width;
        if self.offset == dst.len() {
            self.chunk += 1;
            self.offset = 0;
        }
    }

    #[inline(always)]
    pub(crate) fn write_one(&mut self, value: T) {
        debug_assert_eq!(self.width, 1);
        let dst = &mut self.slices[self.chunk];
        dst[self.offset] = value;
        self.offset += 1;
        if self.offset == dst.len() {
            self.chunk += 1;
            self.offset = 0;
        }
    }
}

fn default_rows_per_chunk<T>(width: usize) -> usize {
    if width == 0 {
        return MIN_CHUNK_ROWS;
    }
    let row_bytes = width.saturating_mul(size_of::<T>()).max(1);
    (CHUNK_BYTES / row_bytes)
        .next_power_of_two()
        .max(MIN_CHUNK_ROWS)
}

impl<T: Word> Values<T> {
    pub fn new(width: usize, spill: Option<&SpillTo>) -> Self {
        Self::with_chunk_rows(width, default_rows_per_chunk::<T>(width), spill)
    }

    pub(crate) fn with_chunk_rows(
        width: usize,
        rows_per_chunk: usize,
        spill: Option<&SpillTo>,
    ) -> Self {
        let spill = spill.filter(|_| cfg!(not(target_arch = "wasm32")));
        Self {
            width,
            storage: Storage::Memory(Memory::new(width, rows_per_chunk, spill)),
        }
    }

    pub fn from_ids(width: usize, ids: Vec<T>) -> Self {
        let rows_per_chunk = default_rows_per_chunk::<T>(width);
        let rows = ids.len().checked_div(width).unwrap_or(0);
        let mut mem = Memory::new(width, rows_per_chunk, None);
        mem.rows = rows;
        if width > 0 && rows > 0 {
            let chunk_words = rows_per_chunk * width;
            if ids.len() <= chunk_words {
                mem.chunks.push(Some(ids));
            } else {
                for slice in ids.chunks(chunk_words) {
                    mem.chunks.push(Some(slice.to_vec()));
                }
            }
        }
        mem.update_fast_limit(width);
        Self {
            width,
            storage: Storage::Memory(mem),
        }
    }

    pub fn is_spilled(&self) -> bool {
        matches!(self.storage, Storage::Disk(_))
    }

    pub(crate) fn fits(&self, count: usize) -> bool {
        match &self.storage {
            Storage::Memory(mem) => {
                let resident = count
                    .saturating_sub(mem.released_rows())
                    .saturating_mul(self.width);
                resident <= mem.spill_at
            }
            Storage::Disk(_) => false,
        }
    }

    #[cfg(test)]
    fn resident_pages(&self) -> usize {
        match &self.storage {
            Storage::Memory(_) => 0,
            Storage::Disk(pages) => {
                usize::from(!pages.head.is_empty()) + usize::from(!pages.tail.is_empty())
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn resident_chunks(&self) -> usize {
        match &self.storage {
            Storage::Memory(mem) => mem.chunks.iter().filter(|c| c.is_some()).count(),
            Storage::Disk(_) => 0,
        }
    }

    #[inline(always)]
    pub(crate) fn row_count(&self) -> usize {
        match &self.storage {
            Storage::Memory(mem) => mem.rows,
            Storage::Disk(pages) => Self::disk_row_count(pages, self.width),
        }
    }

    #[cold]
    #[inline(never)]
    fn disk_row_count(pages: &Pages<T>, width: usize) -> usize {
        pages.len().checked_div(width).unwrap_or(0)
    }

    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        debug_assert_eq!(self.width, 1);
        self.row_count()
    }

    #[inline(always)]
    pub(crate) fn is_chunk_start(&self, row: usize) -> bool {
        match &self.storage {
            Storage::Memory(mem) => (row & mem.mask) == 0,
            Storage::Disk(_) => false,
        }
    }

    pub(crate) fn release_before(&mut self, row: usize) {
        if self.width == 0 {
            return;
        }
        if let Storage::Memory(mem) = &mut self.storage {
            let target = (row >> mem.shift).min(mem.chunks.len());
            if target > mem.released_chunks {
                for chunk in &mut mem.chunks[mem.released_chunks..target] {
                    *chunk = None;
                }
                mem.released_chunks = target;
                mem.update_fast_limit(self.width);
            }
        }
    }

    pub(crate) fn is_released(&self, row: usize) -> bool {
        if self.width == 0 {
            return false;
        }
        match &self.storage {
            Storage::Memory(mem) => (row >> mem.shift) < mem.released_chunks,
            Storage::Disk(pages) => row * self.width < pages.base,
        }
    }

    pub(crate) fn resize_rows(&mut self, count: usize, fill: T) {
        if self.width == 0 {
            if let Storage::Memory(mem) = &mut self.storage {
                mem.rows = count;
            }
            return;
        }
        let Storage::Memory(mem) = &mut self.storage else {
            panic!("states on disk where the search keeps them in memory");
        };
        if count <= mem.rows {
            self.truncate(count);
            return;
        }
        let chunk_words = mem.rows_per_chunk * self.width;
        let needed_chunks = count.div_ceil(mem.rows_per_chunk);
        let rem = count & mem.mask;
        let last_words = if rem == 0 {
            chunk_words
        } else {
            rem * self.width
        };
        let existing = mem.chunks.len();
        if existing > 0 && (mem.rows & mem.mask) != 0 {
            let target = if needed_chunks == existing {
                last_words
            } else {
                chunk_words
            };
            let last = mem.chunks[existing - 1]
                .as_mut()
                .expect("a resident tail chunk");
            if last.len() < target {
                if last.capacity() < target {
                    let cap = if existing == 1 && target < chunk_words / 2 {
                        target
                    } else {
                        chunk_words
                    };
                    last.reserve_exact(cap - last.len());
                }
                last.resize(target, fill);
            }
        }
        for chunk in existing..needed_chunks {
            let target = if chunk + 1 == needed_chunks {
                last_words
            } else {
                chunk_words
            };
            let cap = if chunk == 0 && target < chunk_words / 2 {
                target
            } else {
                chunk_words
            };
            let mut vec = Vec::with_capacity(cap);
            vec.resize(target, fill);
            mem.chunks.push(Some(vec));
        }
        mem.rows = count;
        mem.update_fast_limit(self.width);
    }

    pub(crate) fn take_row_slices(&mut self, start: usize, count: usize) -> RowSlices<'_, T> {
        if count == 0 || self.width == 0 {
            return RowSlices {
                slices: Vec::new(),
                head: 0,
                width: self.width,
            };
        }
        let Storage::Memory(mem) = &mut self.storage else {
            panic!("states on disk where the search keeps them in memory");
        };
        let start_chunk = start >> mem.shift;
        let end_chunk = (start + count - 1) >> mem.shift;
        let chunk_words = mem.rows_per_chunk * self.width;
        let rem = (start + count) & mem.mask;
        let end_words = if rem == 0 {
            chunk_words
        } else {
            rem * self.width
        };
        let mut slices = Vec::with_capacity(end_chunk - start_chunk + 1);
        for (offset, slot) in mem.chunks[start_chunk..=end_chunk].iter_mut().enumerate() {
            let chunk = slot.as_mut().expect("a resident chunk");
            let lo = if offset == 0 {
                (start & mem.mask) * self.width
            } else {
                0
            };
            let hi = if start_chunk + offset == end_chunk {
                end_words
            } else {
                chunk_words
            };
            slices.push(&mut chunk[lo..hi]);
        }
        RowSlices {
            slices,
            head: 0,
            width: self.width,
        }
    }

    #[inline(always)]
    pub(crate) fn row_slice(&self, row: usize) -> &[T] {
        if self.width == 0 {
            return &[];
        }
        let Storage::Memory(mem) = &self.storage else {
            panic!("states on disk where the search keeps them in memory");
        };
        let chunk = mem.chunks[row >> mem.shift]
            .as_ref()
            .expect("a resident chunk");
        let at = (row & mem.mask) * self.width;
        &chunk[at..at + self.width]
    }

    #[inline(always)]
    pub(crate) fn row_slice_mut(&mut self, row: usize) -> &mut [T] {
        if self.width == 0 {
            return &mut [];
        }
        let Storage::Memory(mem) = &mut self.storage else {
            panic!("states on disk where the search keeps them in memory");
        };
        let chunk = mem.chunks[row >> mem.shift]
            .as_mut()
            .expect("a resident chunk");
        let at = (row & mem.mask) * self.width;
        &mut chunk[at..at + self.width]
    }

    #[inline]
    pub fn push(&mut self, state: &[T]) {
        debug_assert_eq!(state.len(), self.width);
        if let Storage::Memory(mem) = &mut self.storage
            && mem.rows < mem.fast_limit
            && let Some(Some(chunk)) = mem.chunks.last_mut()
            && chunk.capacity() - chunk.len() >= self.width
        {
            chunk.extend_from_slice(state);
            mem.rows += 1;
            return;
        }
        self.push_slow(state);
    }

    #[cold]
    #[inline(never)]
    fn push_slow(&mut self, state: &[T]) {
        if self.width == 0 {
            if let Storage::Memory(mem) = &mut self.storage {
                mem.rows += 1;
            }
            return;
        }
        match &mut self.storage {
            Storage::Memory(mem) => {
                let chunk_idx = mem.rows >> mem.shift;
                let chunk_words = mem.rows_per_chunk * self.width;
                if chunk_idx == mem.chunks.len() {
                    let cap = if chunk_idx == 0 { 0 } else { chunk_words };
                    mem.chunks.push(Some(Vec::with_capacity(cap)));
                }
                let chunk = mem.chunks[chunk_idx].as_mut().expect("a resident chunk");
                if chunk.len() + self.width > chunk.capacity() {
                    let remaining = chunk_words - chunk.len();
                    if chunk.capacity() == 0 {
                        chunk.reserve(self.width.max(64).min(remaining));
                    } else if chunk.capacity().saturating_mul(2) >= chunk_words {
                        chunk.reserve_exact(remaining);
                    }
                }
                chunk.extend_from_slice(state);
                mem.rows += 1;
                let resident = (mem.rows - mem.released_rows()) * self.width;
                if resident > mem.spill_at {
                    self.spill();
                } else {
                    mem.update_fast_limit(self.width);
                }
            }
            Storage::Disk(pages) => pages.push(state),
        }
    }

    #[inline]
    pub(crate) fn push_one(&mut self, value: T) {
        debug_assert_eq!(self.width, 1);
        if let Storage::Memory(mem) = &mut self.storage
            && mem.rows < mem.fast_limit
            && let Some(Some(chunk)) = mem.chunks.last_mut()
            && chunk.len() < chunk.capacity()
        {
            chunk.push(value);
            mem.rows += 1;
            return;
        }
        self.push_one_slow(value);
    }

    #[cold]
    #[inline(never)]
    fn push_one_slow(&mut self, value: T) {
        self.push_slow(std::slice::from_ref(&value));
    }

    pub fn truncate(&mut self, count: usize) {
        if self.width == 0 {
            if let Storage::Memory(mem) = &mut self.storage {
                mem.rows = mem.rows.min(count);
            }
            return;
        }
        match &mut self.storage {
            Storage::Memory(mem) => {
                if count >= mem.rows {
                    return;
                }
                mem.rows = count;
                let keep_chunks = count.div_ceil(mem.rows_per_chunk);
                mem.chunks.truncate(keep_chunks);
                mem.released_chunks = mem.released_chunks.min(keep_chunks);
                let rem = count & mem.mask;
                if rem != 0
                    && let Some(last) = mem.chunks.last_mut().and_then(Option::as_mut)
                {
                    last.truncate(rem * self.width);
                }
                mem.update_fast_limit(self.width);
            }
            Storage::Disk(pages) => pages.truncate(count * self.width),
        }
    }

    pub fn read(&self, index: usize) -> Cow<'_, [T]> {
        if self.width == 0 {
            return Cow::Borrowed(&[]);
        }
        match &self.storage {
            Storage::Memory(_) => Cow::Borrowed(self.row_slice(index)),
            Storage::Disk(pages) => {
                let at = index * self.width;
                pages.read(at..at + self.width)
            }
        }
    }

    #[inline]
    pub(crate) fn get(&self, index: usize) -> T {
        debug_assert_eq!(self.width, 1);
        match &self.storage {
            Storage::Memory(mem) => {
                let chunk = mem.chunks[index >> mem.shift]
                    .as_ref()
                    .expect("a resident chunk");
                chunk[index & mem.mask]
            }
            Storage::Disk(pages) => Self::get_disk(pages, index),
        }
    }

    #[cold]
    #[inline(never)]
    fn get_disk(pages: &Pages<T>, index: usize) -> T {
        pages.read(index..index + 1)[0]
    }

    pub(crate) fn set(&mut self, index: usize, value: T) {
        debug_assert_eq!(self.width, 1);
        match &mut self.storage {
            Storage::Memory(mem) => {
                let chunk = mem.chunks[index >> mem.shift]
                    .as_mut()
                    .expect("a resident chunk");
                chunk[index & mem.mask] = value;
            }
            Storage::Disk(pages) => pages.set(index, value),
        }
    }

    pub(crate) fn range(&self, rows: std::ops::Range<usize>) -> Cow<'_, [T]> {
        if rows.is_empty() || self.width == 0 {
            return Cow::Borrowed(&[]);
        }
        match &self.storage {
            Storage::Memory(mem) => {
                let start_chunk = rows.start >> mem.shift;
                let end_chunk = (rows.end - 1) >> mem.shift;
                if start_chunk == end_chunk {
                    let chunk = mem.chunks[start_chunk].as_ref().expect("a resident chunk");
                    let lo = (rows.start & mem.mask) * self.width;
                    let hi = lo + rows.len() * self.width;
                    return Cow::Borrowed(&chunk[lo..hi]);
                }
                let mut out = Vec::with_capacity(rows.len() * self.width);
                let chunk_words = mem.rows_per_chunk * self.width;
                let rem = rows.end & mem.mask;
                let end_words = if rem == 0 {
                    chunk_words
                } else {
                    rem * self.width
                };
                for c in start_chunk..=end_chunk {
                    let chunk = mem.chunks[c].as_ref().expect("a resident chunk");
                    let lo = if c == start_chunk {
                        (rows.start & mem.mask) * self.width
                    } else {
                        0
                    };
                    let hi = if c == end_chunk {
                        end_words
                    } else {
                        chunk_words
                    };
                    out.extend_from_slice(&chunk[lo..hi]);
                }
                Cow::Owned(out)
            }
            Storage::Disk(pages) => pages.read(rows.start * self.width..rows.end * self.width),
        }
    }

    #[inline]
    pub fn expand(&mut self, index: usize, state: &mut Vec<T>) {
        state.clear();
        if self.width == 0 {
            return;
        }
        match &mut self.storage {
            Storage::Memory(mem) => {
                let chunk = mem.chunks[index >> mem.shift]
                    .as_ref()
                    .expect("a resident chunk");
                let at = (index & mem.mask) * self.width;
                state.extend_from_slice(&chunk[at..at + self.width]);
            }
            Storage::Disk(pages) => Self::expand_disk(pages, self.width, index, state),
        }
    }

    #[cold]
    #[inline(never)]
    fn expand_disk(pages: &mut Pages<T>, width: usize, index: usize, state: &mut Vec<T>) {
        let at = index * width;
        if at < pages.written && !pages.in_head(at) {
            let start = pages.base + (at - pages.base) / pages.page * pages.page;
            pages.head = pages.read_file(start, pages.page);
            pages.head_start = start;
        }
        state.extend_from_slice(&pages.read(at..at + width));
    }

    pub fn all(&self, count: usize) -> Cow<'_, [T]> {
        self.range(0..count)
    }

    pub(crate) fn for_chunks(
        &self,
        count: usize,
        mut write: impl FnMut(&[T]) -> io::Result<()>,
    ) -> io::Result<()> {
        if count == 0 || self.width == 0 {
            return Ok(());
        }
        match &self.storage {
            Storage::Memory(mem) => {
                let mut left = count;
                for slot in &mem.chunks {
                    if left == 0 {
                        break;
                    }
                    let chunk = slot.as_ref().expect("a resident chunk");
                    let take = left.min(mem.rows_per_chunk);
                    write(&chunk[..take * self.width])?;
                    left -= take;
                }
                Ok(())
            }
            Storage::Disk(pages) => {
                let end = count * self.width;
                for at in (pages.base..end).step_by(pages.page) {
                    write(&pages.try_read(at..(at + pages.page).min(end))?)?;
                }
                Ok(())
            }
        }
    }

    fn spill(&mut self) {
        let Storage::Memory(mem) = &mut self.storage else {
            return;
        };
        let Some(directory) = &mem.spill_to else {
            return;
        };
        let Ok((file, path)) = create(directory, "states") else {
            mem.spill_at = usize::MAX;
            return;
        };
        let base = mem.released_rows() * self.width;
        let total = mem.rows * self.width;
        let resident = total - base;
        let page = (PAGE_BYTES / size_of::<T>() / self.width)
            .min(resident / self.width / 4)
            .max(1)
            * self.width;
        let written_resident = (resident - 1) / page * page;
        let mut pages = Pages {
            base,
            page,
            head_start: base,
            head: Vec::new(),
            tail: Vec::with_capacity(page),
            written: base,
            is_failed: false,
            file: Mutex::new(PageFile::new(file)),
            path: Removed(path),
        };
        let mut disk_left = written_resident;
        for slot in &mem.chunks[mem.released_chunks..] {
            let mut slice = slot.as_ref().expect("a resident chunk").as_slice();
            while disk_left > 0 && !slice.is_empty() {
                if pages.tail.is_empty() && slice.len() >= page && disk_left >= page {
                    if pages.write(pages.written, &slice[..page]).is_err() {
                        mem.spill_at = usize::MAX;
                        return;
                    }
                    pages.written += page;
                    disk_left -= page;
                    slice = &slice[page..];
                } else {
                    let take = (page - pages.tail.len()).min(slice.len()).min(disk_left);
                    pages.tail.extend_from_slice(&slice[..take]);
                    slice = &slice[take..];
                    if pages.tail.len() == page {
                        let tail = std::mem::take(&mut pages.tail);
                        let wrote = pages.write(pages.written, &tail);
                        pages.tail = tail;
                        if wrote.is_err() {
                            mem.spill_at = usize::MAX;
                            return;
                        }
                        pages.written += page;
                        disk_left -= page;
                        pages.tail.clear();
                    }
                }
            }
            if !slice.is_empty() {
                pages.tail.extend_from_slice(slice);
            }
        }
        self.storage = Storage::Disk(Box::new(pages));
    }
}

struct Pages<T> {
    base: usize,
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
        assert!(length >= self.base);
        if length < self.written {
            let start = self.base + (length - self.base) / self.page * self.page;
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

    fn try_read(&self, range: std::ops::Range<usize>) -> io::Result<Cow<'_, [T]>> {
        assert!(range.start >= self.base && range.end <= self.len());
        if range.start >= self.written {
            return Ok(Cow::Borrowed(
                &self.tail[range.start - self.written..range.end - self.written],
            ));
        }
        if self.in_head(range.start) && range.end <= self.head_start + self.head.len() {
            return Ok(Cow::Borrowed(
                &self.head[range.start - self.head_start..range.end - self.head_start],
            ));
        }
        let on_disk = range.end.min(self.written) - range.start;
        let mut values = self.try_read_file(range.start, on_disk)?;
        if range.end > self.written {
            values.extend_from_slice(&self.tail[..range.end - self.written]);
        }
        Ok(Cow::Owned(values))
    }

    fn read(&self, range: std::ops::Range<usize>) -> Cow<'_, [T]> {
        self.try_read(range).unwrap_or_else(|error| {
            panic!(
                "reading the states back from {}: {error}",
                self.path.0.display()
            )
        })
    }

    fn set(&mut self, index: usize, value: T) {
        assert!(index >= self.base);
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
        file.write_words((at - self.base) as u64 * size_of::<T>() as u64, values)
    }

    fn try_read_file(&self, at: usize, length: usize) -> io::Result<Vec<T>> {
        let mut file = self.file.lock().unwrap_or_else(PoisonError::into_inner);
        file.read_words((at - self.base) as u64 * size_of::<T>() as u64, length)
    }

    fn read_file(&self, at: usize, length: usize) -> Vec<T> {
        self.try_read_file(at, length).unwrap_or_else(|error| {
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
        assert_eq!(values.all(100).len(), 300);
    }

    #[test]
    fn chunks_grow_release_truncate_and_write_across_boundaries() {
        let mut values = Values::with_chunk_rows(3, 8, None);
        for index in 0..27 {
            values.push(&state(index));
        }
        assert_eq!(values.row_count(), 27);
        assert_eq!(values.resident_chunks(), 4);
        // Single-chunk range borrows; cross-chunk range copies.
        assert!(matches!(values.range(8..16), Cow::Borrowed(_)));
        assert!(matches!(values.range(6..10), Cow::Owned(_)));
        let expected: Vec<Id> = (6..10).flat_map(state).collect();
        assert_eq!(*values.range(6..10), expected[..]);
        for index in 0..27 {
            assert_eq!(*values.read(index), state(index));
            assert!(!values.is_released(index));
        }
        // Resize and write in parallel-style disjoint row slices spanning chunks.
        values.resize_rows(45, 0);
        {
            let mut slices = values.take_row_slices(27, 18);
            let mut first = slices.take_front(7);
            let mut second = slices.take_front(11);
            for index in 27..34 {
                first.write_row(&state(index));
            }
            for index in 34..45 {
                second.write_row(&state(index));
            }
        }
        assert_eq!(values.resident_chunks(), 6);
        for index in 0..45 {
            assert_eq!(*values.read(index), state(index));
        }
        // Release chunks strictly before row 20 (chunks 0 and 1, rows 0..16).
        values.release_before(20);
        assert_eq!(values.resident_chunks(), 4);
        for index in 0..16 {
            assert!(values.is_released(index));
        }
        for index in 16..45 {
            assert!(!values.is_released(index));
            assert_eq!(*values.read(index), state(index));
        }
        // Truncate back across a chunk boundary and re-push.
        values.truncate(26);
        assert_eq!(values.row_count(), 26);
        assert_eq!(values.resident_chunks(), 2);
        for index in 26..35 {
            values.push(&state(index));
        }
        let expected: Vec<Id> = (16..35).flat_map(state).collect();
        assert_eq!(*values.range(16..35), expected[..]);
    }

    #[test]
    fn spills_remaining_resident_chunks_after_release() {
        let directory = directory("released-spill");
        let spill = SpillTo {
            directory: directory.clone(),
            states: Some(12),
        };
        let mut values = Values::with_chunk_rows(3, 8, Some(&spill));
        for index in 0..10 {
            values.push(&state(index));
        }
        assert!(!values.is_spilled());
        values.release_before(8);
        assert_eq!(values.resident_chunks(), 1);
        for index in 10..40 {
            values.push(&state(index));
        }
        assert!(values.is_spilled());
        for index in 0..8 {
            assert!(values.is_released(index));
        }
        let mut current = Vec::new();
        for index in 8..40 {
            assert!(!values.is_released(index));
            assert_eq!(*values.read(index), state(index));
            values.expand(index, &mut current);
            assert_eq!(current, state(index));
        }
        drop(values);
        assert_eq!(files(&directory), 0);
        std::fs::remove_dir_all(directory).expect("removed");
    }

    #[test]
    fn resize_rows_after_releasing_chunk_aligned_tail() {
        let mut values = Values::with_chunk_rows(2, 8, None);
        for index in 0..8 {
            values.push(&[index as Id, (index * 3) as Id]);
        }
        assert_eq!(values.resident_chunks(), 1);
        values.release_before(8);
        assert_eq!(values.resident_chunks(), 0);
        values.resize_rows(16, 0);
        assert_eq!(values.resident_chunks(), 1);
        let mut slices = values.take_row_slices(8, 8);
        let mut writer = slices.take_front(8);
        for index in 8..16 {
            writer.write_row(&[index as Id, (index * 3) as Id]);
        }
        for index in 8..16 {
            assert_eq!(*values.read(index), [index as Id, (index * 3) as Id]);
        }
    }
}
