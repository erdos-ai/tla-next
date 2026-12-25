use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::fs::File;
use std::io::{self, BufReader, BufWriter, Read, Write};
#[cfg(not(unix))]
use std::io::{Seek, SeekFrom};
#[cfg(unix)]
use std::os::unix::fs::FileExt;
use std::path::Path;
#[cfg(not(unix))]
use std::sync::{Mutex, PoisonError};

use crate::spill::{Removed, create};

const RECORD_BYTES: usize = 12;
const PAGE: usize = 256;
type Entry = (u64, u32);

#[derive(Default)]
pub(crate) struct Runs {
    levels: Vec<Option<Run>>,
    flushes: u64,
}

struct Run {
    file: File,
    #[cfg(not(unix))]
    cursor: Mutex<()>,
    path: Removed,
    pages: Vec<u64>,
    len: u64,
    last: u64,
    flush: u64,
}

impl Run {
    fn find(&self, fp: u64) -> io::Result<Option<u32>> {
        if fp > self.last {
            return Ok(None);
        }
        let Some(page) = self
            .pages
            .partition_point(|&first| first <= fp)
            .checked_sub(1)
        else {
            return Ok(None);
        };
        let start = page as u64 * PAGE as u64;
        let count = (self.len - start).min(PAGE as u64) as usize;
        let mut bytes = [0; RECORD_BYTES * PAGE];
        let records = &mut bytes[..count * RECORD_BYTES];
        let offset = start * RECORD_BYTES as u64;
        #[cfg(unix)]
        self.file.read_exact_at(records, offset)?;
        #[cfg(not(unix))]
        {
            let _guard = self.cursor.lock().unwrap_or_else(PoisonError::into_inner);
            let mut file = &self.file;
            file.seek(SeekFrom::Start(offset))?;
            file.read_exact(records)?;
        }
        let records = records.as_chunks::<RECORD_BYTES>().0;
        Ok(records
            .binary_search_by_key(&fp, key)
            .ok()
            .map(|i| index(&records[i])))
    }
}

fn key(record: &[u8; RECORD_BYTES]) -> u64 {
    u64::from_le_bytes(record[..8].try_into().unwrap())
}

fn index(record: &[u8; RECORD_BYTES]) -> u32 {
    u32::from_le_bytes(record[8..].try_into().unwrap())
}

struct Reader {
    file: BufReader<File>,
    left: u64,
}

impl Reader {
    fn new(run: &Run) -> io::Result<Self> {
        Ok(Self {
            file: BufReader::new(File::open(&run.path.0)?),
            left: run.len,
        })
    }

    fn next(&mut self) -> io::Result<Option<Entry>> {
        if self.left == 0 {
            return Ok(None);
        }
        let mut record = [0; RECORD_BYTES];
        self.file.read_exact(&mut record)?;
        self.left -= 1;
        Ok(Some((key(&record), index(&record))))
    }
}

fn merge(
    runs: &[Option<Run>],
    entries: Vec<Entry>,
    mut visit: impl FnMut(Entry) -> io::Result<()>,
) -> io::Result<()> {
    let mut readers = runs
        .iter()
        .flatten()
        .map(Reader::new)
        .collect::<io::Result<Vec<_>>>()?;
    let mut heads = BinaryHeap::with_capacity(readers.len() + 1);
    for (i, reader) in readers.iter_mut().enumerate() {
        if let Some(entry) = reader.next()? {
            heads.push(Reverse((entry, i)));
        }
    }
    let mut memory = entries.into_iter();
    if let Some(entry) = memory.next() {
        heads.push(Reverse((entry, readers.len())));
    }
    while let Some(Reverse((entry, i))) = heads.pop() {
        visit(entry)?;
        let next = match readers.get_mut(i) {
            Some(reader) => reader.next()?,
            None => memory.next(),
        };
        if let Some(entry) = next {
            heads.push(Reverse((entry, i)));
        }
    }
    Ok(())
}

impl Runs {
    pub(crate) fn is_empty(&self) -> bool {
        self.levels.is_empty()
    }

    pub(crate) fn find(&self, fp: u64) -> io::Result<Option<u32>> {
        self.find_since(fp, 0)
    }

    /// How many times entries went to disk, for `find_since`.
    pub(crate) fn flushes(&self) -> u64 {
        self.flushes
    }

    /// Finds a fingerprint in the runs written after the first `flushes`, which hold every entry
    /// flushed since, and maybe older ones they were merged with.
    pub(crate) fn find_since(&self, fp: u64, flushes: u64) -> io::Result<Option<u32>> {
        for run in self.levels.iter().flatten() {
            if run.flush > flushes
                && let Some(index) = run.find(fp)?
            {
                return Ok(Some(index));
            }
        }
        Ok(None)
    }

    pub(crate) fn flush(&mut self, directory: &Path, entries: Vec<Entry>) -> io::Result<()> {
        let level = self
            .levels
            .iter()
            .position(Option::is_none)
            .unwrap_or(self.levels.len());
        let (file, path) = create(directory, "fps")?;
        let mut run = Run {
            file,
            #[cfg(not(unix))]
            cursor: Mutex::new(()),
            path: Removed(path),
            pages: Vec::new(),
            len: 0,
            last: 0,
            flush: self.flushes + 1,
        };
        {
            let mut out = BufWriter::new(&run.file);
            merge(&self.levels[..level], entries, |(fp, index)| {
                if run.len.is_multiple_of(PAGE as u64) {
                    run.pages.push(fp);
                }
                out.write_all(&fp.to_le_bytes())?;
                out.write_all(&index.to_le_bytes())?;
                run.last = fp;
                run.len += 1;
                Ok(())
            })?;
            out.flush()?;
        }
        if level == self.levels.len() {
            self.levels.push(None);
        }
        self.levels[..level].fill_with(|| None);
        self.levels[level] = Some(run);
        self.flushes += 1;
        Ok(())
    }

    pub(crate) fn visit_sorted(
        &self,
        entries: Vec<Entry>,
        mut visit: impl FnMut(u64) -> io::Result<()>,
    ) -> io::Result<()> {
        merge(&self.levels, entries, |(fp, _)| visit(fp))
    }
}
