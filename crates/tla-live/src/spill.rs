use std::borrow::Cow;
use std::ops::Range;
use std::path::PathBuf;

use crate::Declined;

#[derive(Clone, Debug)]
pub struct SpillTo {
    /// Must point to an existing directory.
    pub directory: PathBuf,
    /// Maximum BFS states or liveness graph nodes in memory before spilling.
    /// `None` budgets [`SPILL_BYTES`] for state values or for graph node and edge records.
    pub states: Option<usize>,
}

pub const SPILL_BYTES: usize = 1 << 30;

type Record = [u32; 2];

pub(crate) struct Records(Storage);

enum Storage {
    Memory(Vec<Record>),
    #[cfg(not(target_arch = "wasm32"))]
    Disk(Box<disk::Pages>),
}

impl Default for Records {
    fn default() -> Self {
        Self(Storage::Memory(Vec::new()))
    }
}

impl Records {
    pub(crate) fn from_vec(records: Vec<Record>) -> Self {
        Self(Storage::Memory(records))
    }

    /// The records, where they are in memory.
    pub(crate) fn as_slice(&self) -> Option<&[Record]> {
        match &self.0 {
            Storage::Memory(records) => Some(records),
            #[cfg(not(target_arch = "wasm32"))]
            Storage::Disk(_) => None,
        }
    }

    pub(crate) fn len(&self) -> usize {
        match &self.0 {
            Storage::Memory(records) => records.len(),
            #[cfg(not(target_arch = "wasm32"))]
            Storage::Disk(pages) => pages.len(),
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn spill(&mut self, directory: &std::path::Path) -> Result<(), Declined> {
        if let Storage::Memory(records) = &self.0 {
            self.0 = Storage::Disk(Box::new(disk::Pages::new(directory, records)?));
        }
        Ok(())
    }

    pub(crate) fn push(&mut self, record: Record) -> Result<(), Declined> {
        match &mut self.0 {
            Storage::Memory(records) => records.push(record),
            #[cfg(not(target_arch = "wasm32"))]
            Storage::Disk(pages) => pages.extend(std::iter::once(record))?,
        }
        Ok(())
    }

    pub(crate) fn extend(
        &mut self,
        records: impl ExactSizeIterator<Item = Record>,
    ) -> Result<(), Declined> {
        match &mut self.0 {
            Storage::Memory(values) => values.extend(records),
            #[cfg(not(target_arch = "wasm32"))]
            Storage::Disk(pages) => pages.extend(records)?,
        }
        Ok(())
    }

    pub(crate) fn get(&self, index: usize) -> Result<Record, Declined> {
        match &self.0 {
            Storage::Memory(records) => Ok(records[index]),
            #[cfg(not(target_arch = "wasm32"))]
            Storage::Disk(pages) => pages.get(index),
        }
    }

    pub(crate) fn read(&self, range: Range<usize>) -> Result<Cow<'_, [Record]>, Declined> {
        match &self.0 {
            Storage::Memory(records) => Ok(Cow::Borrowed(&records[range])),
            #[cfg(not(target_arch = "wasm32"))]
            Storage::Disk(pages) => pages.read(range),
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
mod disk {
    use super::{Cow, Declined, PathBuf, Range, Record};
    use std::collections::hash_map::RandomState;
    use std::fs::{File, OpenOptions};
    use std::hash::{BuildHasher, Hasher};
    use std::io::{self, ErrorKind, Seek, SeekFrom, Write};
    use std::path::Path;
    use std::sync::{Mutex, PoisonError};

    pub(super) const PAGE: usize = 4096;
    const WIDTH: usize = size_of::<Record>();
    /// The records read at once, kept for a reader that goes on to their neighbors.
    const BLOCK: usize = 64;

    pub(super) struct Pages {
        written: usize,
        tail: Vec<Record>,
        file: PageFile,
        path: Removed,
    }

    struct Removed(PathBuf);

    #[cfg(not(any(unix, windows)))]
    impl Drop for Removed {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
        }
    }

    struct Block {
        start: usize,
        count: usize,
        bytes: [u8; BLOCK * WIDTH],
    }

    struct PageFile {
        file: File,
        block: Mutex<Block>,
        #[cfg(not(any(unix, windows)))]
        cursor: std::sync::Mutex<()>,
    }

    impl PageFile {
        fn new(file: File) -> Self {
            Self {
                file,
                block: Mutex::new(Block {
                    start: 0,
                    count: 0,
                    bytes: [0; BLOCK * WIDTH],
                }),
                #[cfg(not(any(unix, windows)))]
                cursor: std::sync::Mutex::new(()),
            }
        }

        fn write(&mut self, start: usize, records: &[Record]) -> io::Result<()> {
            self.block
                .get_mut()
                .unwrap_or_else(PoisonError::into_inner)
                .count = 0;
            self.file
                .seek(SeekFrom::Start(start as u64 * WIDTH as u64))?;
            let mut bytes = Vec::with_capacity(records.len().min(PAGE) * WIDTH);
            for chunk in records.chunks(PAGE) {
                bytes.clear();
                bytes.extend(chunk.iter().flatten().flat_map(|word| word.to_le_bytes()));
                self.file.write_all(&bytes)?;
            }
            Ok(())
        }

        fn read(&self, index: usize, bytes: &mut [u8]) -> io::Result<()> {
            let start = index as u64 * WIDTH as u64;
            #[cfg(unix)]
            {
                std::os::unix::fs::FileExt::read_exact_at(&self.file, bytes, start)
            }
            #[cfg(windows)]
            {
                use std::os::windows::fs::FileExt;
                let mut done = 0;
                while done < bytes.len() {
                    match self.file.seek_read(&mut bytes[done..], start + done as u64) {
                        Ok(0) => return Err(ErrorKind::UnexpectedEof.into()),
                        Ok(count) => done += count,
                        Err(error) if error.kind() == ErrorKind::Interrupted => {}
                        Err(error) => return Err(error),
                    }
                }
                Ok(())
            }
            #[cfg(not(any(unix, windows)))]
            {
                use std::io::Read;
                let _cursor = self
                    .cursor
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                let mut file = &self.file;
                file.seek(SeekFrom::Start(start))?;
                file.read_exact(bytes)
            }
        }
    }

    fn decode(bytes: &[u8; WIDTH]) -> Record {
        let [a, b, c, d, e, f, g, h] = *bytes;
        [
            u32::from_le_bytes([a, b, c, d]),
            u32::from_le_bytes([e, f, g, h]),
        ]
    }

    fn failure(path: &Path, error: io::Error) -> Declined {
        Declined(format!(
            "accessing liveness graph {}: {error}",
            path.display()
        ))
    }

    impl Pages {
        pub(super) fn new(directory: &Path, records: &[Record]) -> Result<Self, Declined> {
            let mut name = RandomState::new().build_hasher().finish();
            let (file, path) = loop {
                let path = directory.join(format!("tla-next-{name:016x}.live"));
                let mut options = OpenOptions::new();
                options.read(true).write(true).create_new(true);
                #[cfg(unix)]
                {
                    use std::os::unix::fs::OpenOptionsExt;
                    options.mode(0o600);
                }
                #[cfg(windows)]
                {
                    use std::os::windows::fs::OpenOptionsExt;
                    const FILE_FLAG_DELETE_ON_CLOSE: u32 = 0x0400_0000;
                    options.custom_flags(FILE_FLAG_DELETE_ON_CLOSE);
                }
                match options.open(&path) {
                    Ok(file) => {
                        #[cfg(unix)]
                        std::fs::remove_file(&path).map_err(|error| failure(&path, error))?;
                        break (file, Removed(path));
                    }
                    Err(error) if error.kind() == ErrorKind::AlreadyExists => {
                        name = name.wrapping_add(1)
                    }
                    Err(error) => return Err(failure(&path, error)),
                }
            };
            let mut pages = Self {
                written: records.len(),
                tail: Vec::new(),
                file: PageFile::new(file),
                path,
            };
            pages
                .file
                .write(0, records)
                .map_err(|error| failure(&pages.path.0, error))?;
            Ok(pages)
        }

        pub(super) fn len(&self) -> usize {
            self.written + self.tail.len()
        }

        pub(super) fn extend(
            &mut self,
            mut records: impl ExactSizeIterator<Item = Record>,
        ) -> Result<(), Declined> {
            let before = self.len();
            while records.len() > 0 {
                let room = PAGE - self.len() % PAGE;
                self.tail.extend(records.by_ref().take(room));
                if self.len().is_multiple_of(PAGE) {
                    if let Err(error) = self.file.write(self.written, &self.tail) {
                        self.tail.truncate(before.saturating_sub(self.written));
                        self.written = self.written.min(before);
                        return Err(failure(&self.path.0, error));
                    }
                    self.written += self.tail.len();
                    self.tail.clear();
                }
            }
            Ok(())
        }

        pub(super) fn get(&self, index: usize) -> Result<Record, Declined> {
            if index >= self.written {
                return Ok(self.tail[index - self.written]);
            }
            let read = self.in_block(index..index + 1, |records| decode(&records[0]));
            if let Some(record) = read? {
                return Ok(record);
            }
            let mut bytes = [0; WIDTH];
            self.file
                .read(index, &mut bytes)
                .map_err(|error| failure(&self.path.0, error))?;
            Ok(decode(&bytes))
        }

        /// What `take` gives of the written records of a range from the block that holds them all:
        /// none where they lie in several, or another thread has the block.
        fn in_block<T>(
            &self,
            range: Range<usize>,
            take: impl FnOnce(&[[u8; WIDTH]]) -> T,
        ) -> Result<Option<T>, Declined> {
            let start = range.start / BLOCK * BLOCK;
            if range.end > start + BLOCK {
                return Ok(None);
            }
            let Ok(mut block) = self.file.block.try_lock() else {
                return Ok(None);
            };
            if block.start != start || range.end > start + block.count {
                let count = (self.written - start).min(BLOCK);
                block.count = 0;
                self.file
                    .read(start, &mut block.bytes[..count * WIDTH])
                    .map_err(|error| failure(&self.path.0, error))?;
                (block.start, block.count) = (start, count);
            }
            let records = block.bytes.as_chunks::<WIDTH>().0;
            Ok(Some(take(&records[range.start - start..range.end - start])))
        }

        pub(super) fn read(&self, range: Range<usize>) -> Result<Cow<'_, [Record]>, Declined> {
            if range.start >= self.written {
                return Ok(Cow::Borrowed(
                    &self.tail[range.start - self.written..range.end - self.written],
                ));
            }
            if range.end <= self.written {
                let decoded = |records: &[[u8; WIDTH]]| records.iter().map(decode).collect();
                if let Some(values) = self.in_block(range.clone(), decoded)? {
                    return Ok(Cow::Owned(values));
                }
            }
            let mut values = Vec::with_capacity(range.len());
            let end = range.end.min(self.written);
            let mut bytes = [0; BLOCK * WIDTH];
            for start in (range.start..end).step_by(BLOCK) {
                let bytes = &mut bytes[..(end - start).min(BLOCK) * WIDTH];
                self.file
                    .read(start, bytes)
                    .map_err(|error| failure(&self.path.0, error))?;
                values.extend(bytes.as_chunks::<WIDTH>().0.iter().map(decode));
            }
            values.extend_from_slice(&self.tail[..range.end.saturating_sub(self.written)]);
            Ok(Cow::Owned(values))
        }
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use std::fs;

    fn record(index: usize) -> Record {
        [index as u32, !(index as u32)]
    }

    #[test]
    fn reads_nodes_and_edges_across_pages_and_removes_files_on_drop() {
        let directory =
            std::env::temp_dir().join(format!("tla-next-live-pages-{}", std::process::id()));
        fs::create_dir_all(&directory).unwrap();
        let mut records = Records::default();
        let split = disk::PAGE - 1;
        let count = 4 * disk::PAGE + 17;
        records.extend((0..split).map(record)).unwrap();
        assert!(matches!(records.read(1..4).unwrap(), Cow::Borrowed(_)));
        assert_eq!(fs::read_dir(&directory).unwrap().count(), 0);
        records.spill(&directory).unwrap();
        assert!(matches!(records.0, Storage::Disk(_)));
        assert!(matches!(records.read(1..4).unwrap(), Cow::Owned(_)));
        #[cfg(unix)]
        assert_eq!(fs::read_dir(&directory).unwrap().count(), 0);
        records.push(record(split)).unwrap();
        records.extend((split + 1..count).map(record)).unwrap();
        assert_eq!(records.len(), count);
        for index in (0..count).rev().step_by(67) {
            assert_eq!(records.get(index).unwrap(), record(index));
        }
        for range in [0..0, split..split + 2, 3..count, count..count] {
            assert_eq!(
                &*records.read(range.clone()).unwrap(),
                range.map(record).collect::<Vec<_>>()
            );
        }
        std::thread::scope(|scope| {
            for thread in 0..4 {
                let records = &records;
                scope.spawn(move || {
                    for index in (thread..count - 200).step_by(41) {
                        assert_eq!(records.get(index).unwrap(), record(index));
                        assert_eq!(
                            &*records.read(index..index + 200).unwrap(),
                            (index..index + 200).map(record).collect::<Vec<_>>()
                        );
                    }
                });
            }
        });
        drop(records);
        assert_eq!(fs::read_dir(&directory).unwrap().count(), 0);
        fs::remove_dir(directory).unwrap();
    }

    #[test]
    fn keeps_records_if_migration_fails() {
        let mut records = Records::default();
        records.push(record(5)).unwrap();
        let missing =
            std::env::temp_dir().join(format!("tla-next-live-missing-{}/none", std::process::id()));
        assert!(records.spill(&missing).is_err());
        assert_eq!(records.get(0).unwrap(), record(5));
    }
}
