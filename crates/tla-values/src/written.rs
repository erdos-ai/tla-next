//! The files and directories a run makes or writes as TLC would, each as it was before the run
//! first touched it. A run that declines hands the model to another checker, which must find the
//! file system as the run found it, so a decline puts back what the run wrote ([`restore`]).
//!
//! Each top-level check keeps a journal of its own ([`mark`] makes it where the thread has none),
//! which its nested scopes share and which the threads it starts take with them ([`current`],
//! [`Journal::enter`]): two checks in one process, as a host runs them, never put back what the
//! other wrote. The journal lets go of what it kept once the check that made it ends without a
//! decline ([`release`]).

use std::cell::RefCell;
use std::collections::HashSet;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

enum Before {
    File(PathBuf, Option<(Vec<u8>, std::fs::Metadata)>),
    LargeFile(PathBuf, Backup),
    Replaced(PathBuf, PathBuf),
    Renamed(PathBuf, PathBuf),
    Directory(PathBuf),
    Deleted(PathBuf, PathBuf),
    Mark,
}

/// What the run kept, oldest first.
#[derive(Default)]
struct Entries {
    befores: Vec<Before>,
    /// The files among the first `indexed` entries that were kept since the last mark there.
    files: HashSet<PathBuf>,
    indexed: usize,
}

impl Entries {
    fn len(&self) -> usize {
        self.befores.len()
    }

    fn push(&mut self, before: Before) {
        self.befores.push(before);
    }

    fn pop(&mut self) -> Option<Before> {
        self.forget_files();
        self.befores.pop()
    }

    fn take(&mut self) -> Vec<Before> {
        self.forget_files();
        std::mem::take(&mut self.befores)
    }

    fn remove_mark(&mut self, at: usize) {
        if matches!(self.befores.get(at), Some(Before::Mark)) {
            self.forget_files();
            self.befores.remove(at);
        }
    }

    fn forget_files(&mut self) {
        self.files.clear();
        self.indexed = 0;
    }

    /// Whether the file was kept since the last mark.
    fn holds_file(&mut self, path: &Path) -> bool {
        let added = &self.befores[self.indexed..];
        let mark = added
            .iter()
            .rposition(|before| matches!(before, Before::Mark));
        if mark.is_some() {
            self.files.clear();
        }
        for before in &added[mark.map_or(0, |mark| mark + 1)..] {
            if let Before::File(kept, _) | Before::LargeFile(kept, _) = before {
                self.files.insert(kept.clone());
            }
        }
        self.indexed = self.befores.len();
        self.files.contains(path)
    }
}

/// What one top-level check wrote, each file and directory as it was before, shared by the threads
/// of that check, which also share through it the check's `-maxSetSize` past the default bound
/// ([`crate::raise_set_bound`]).
#[derive(Clone, Default)]
pub struct Journal {
    kept: Arc<Kept>,
    expand_values: bool,
}

#[derive(Default)]
struct Kept {
    entries: Mutex<Entries>,
    terse: AtomicBool,
    is_set_bound_raised: AtomicBool,
    set_bound_reached: AtomicUsize,
}

thread_local! {
    static CURRENT: RefCell<Option<Journal>> = const { RefCell::new(None) };
}

impl Journal {
    fn lock(&self) -> MutexGuard<'_, Entries> {
        self.kept
            .entries
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// TLCGlobals.expand is false for each thread of a check under -terse.
    pub fn set_terse(&self, terse: bool) {
        self.kept.terse.store(terse, Ordering::Relaxed);
    }

    pub(crate) fn set_set_bound_raised(&self, is_raised: bool) {
        self.kept
            .is_set_bound_raised
            .store(is_raised, Ordering::Relaxed);
    }

    pub(crate) fn is_set_bound_raised(&self) -> bool {
        self.kept.is_set_bound_raised.load(Ordering::Relaxed)
    }

    pub(crate) fn note_set_bound_reached(&self) {
        self.kept.set_bound_reached.fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn count_set_bound_reached(&self) -> usize {
        self.kept.set_bound_reached.load(Ordering::Relaxed)
    }

    /// TLCWorker starts its own JVM with value expansion enabled.
    pub fn enter_expanding_values(&self) -> Entered {
        Self {
            kept: Arc::clone(&self.kept),
            expand_values: true,
        }
        .enter()
    }

    /// Makes this the journal of the thread until what it returns is dropped.
    pub fn enter(&self) -> Entered {
        Entered {
            previous: CURRENT.with(|current| current.replace(Some(self.clone()))),
        }
    }
}

/// A thread's journal while it is kept, and the one before it after.
pub struct Entered {
    previous: Option<Journal>,
}

impl Drop for Entered {
    fn drop(&mut self) {
        let previous = self.previous.take();
        CURRENT.with(|current| *current.borrow_mut() = previous);
    }
}

/// The journal of the check this thread runs for, for a thread it starts to take ([`enter`]).
pub fn current() -> Option<Journal> {
    CURRENT.with(|current| current.borrow().clone())
}

pub fn is_terse() -> bool {
    CURRENT.with(|current| {
        current
            .borrow()
            .as_ref()
            .is_some_and(|j| !j.expand_values && j.kept.terse.load(Ordering::Relaxed))
    })
}

pub fn is_expanding_worker() -> bool {
    CURRENT.with(|current| current.borrow().as_ref().is_some_and(|j| j.expand_values))
}

/// Runs `work` with `journal`, the one [`current`] gave the thread that starts this one.
pub fn enter<T>(journal: Option<&Journal>, work: impl FnOnce() -> T) -> T {
    let _entered = journal.map(Journal::enter);
    work()
}

/// Keeps a file as it is before the run writes it: its bytes, or that there is none. A file it
/// can't read, but for one that isn't there, it can't keep, and the run must not write it: the
/// read's error. So too a thread outside any check, whose write nothing could put back.
pub fn keep_file(path: &Path) -> std::io::Result<()> {
    keep(path, false)
}

/// Keeps a previous checkpoint on disk until the run commits the replacement.
pub fn keep_replacement(path: &Path) -> std::io::Result<()> {
    keep(path, true)
}

fn keep(path: &Path, on_disk: bool) -> std::io::Result<()> {
    let Some(journal) = current() else {
        return Err(std::io::Error::other("a write outside a check's journal"));
    };
    if journal.lock().holds_file(path) {
        return Ok(());
    }
    // Only a regular file has bytes to keep: a read of a pipe or a device may never end, and a
    // write to one nothing puts back.
    if let Ok(metadata) = std::fs::metadata(path) {
        if metadata.is_dir() {
            return Ok(());
        }
        if !metadata.is_file() {
            return Err(std::io::Error::other("a file that isn't a regular file"));
        }
        if on_disk {
            return keep_large_file(path);
        }
        if metadata.len() > MOST_IN_MEMORY && keep_large_file(path).is_ok() {
            return Ok(());
        }
    }
    let (path, before) = match std::fs::read(path) {
        Ok(bytes) => (path.to_path_buf(), Some((bytes, std::fs::metadata(path)?))),
        // `read` follows a link: where the link is there and its target isn't, the run makes the
        // target, through the link, and the link stays. What a decline removes is the target.
        Err(error) if matches!(error.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => {
            (get_destination(path)?, None)
        }
        Err(error) => return Err(error),
    };
    journal.lock().push(Before::File(path, before));
    Ok(())
}

/// The longest file whose bytes are kept in memory, where the disk has room for a longer one's.
pub const MOST_IN_MEMORY: u64 = 64 << 20;

struct Backup(PathBuf);

impl Drop for Backup {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Keeps a large file on disk through a possible rollback.
pub fn keep_large_file(path: &Path) -> std::io::Result<()> {
    let journal =
        current().ok_or_else(|| std::io::Error::other("a write outside a check's journal"))?;
    let mut source = std::fs::File::open(path)?;
    let mut options = std::fs::File::options();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    for index in 0.. {
        let backup =
            std::env::temp_dir().join(format!(".tla-next-dump-{}-{index}", std::process::id()));
        let mut copy = match options.open(&backup) {
            Err(error) if error.kind() == ErrorKind::AlreadyExists => continue,
            result => result?,
        };
        let backup = Backup(backup);
        std::io::copy(&mut source, &mut copy)?;
        copy.set_modified(source.metadata()?.modified()?)?;
        journal
            .lock()
            .push(Before::LargeFile(path.to_owned(), backup));
        return Ok(());
    }
    unreachable!()
}

fn get_destination(path: &Path) -> std::io::Result<PathBuf> {
    // As many links as Linux follows (`MAXSYMLINKS`).
    const MOST_LINKS: usize = 40;
    let mut destination = path.to_path_buf();
    for _ in 0..=MOST_LINKS {
        match std::fs::symlink_metadata(&destination) {
            Err(error)
                if matches!(error.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) =>
            {
                return Ok(destination);
            }
            Err(error) => return Err(error),
            Ok(metadata) if metadata.file_type().is_symlink() => {
                let target = std::fs::read_link(&destination)?;
                destination = match destination.parent() {
                    Some(parent) if target.is_relative() => parent.join(target),
                    _ => target,
                };
            }
            Ok(_) => return Err(std::io::Error::other("a file that came as it was read")),
        }
    }
    Err(std::io::Error::other("a chain of links too long to follow"))
}

/// `create_dir_all`, keeping each directory it makes. Outside any check it makes none.
pub fn create_dir_all(path: &Path) -> std::io::Result<()> {
    let Some(journal) = current() else {
        return Err(std::io::Error::other("a write outside a check's journal"));
    };
    let mut missing = Vec::new();
    let mut at = Some(path);
    while let Some(directory) = at.filter(|directory| !directory.as_os_str().is_empty()) {
        if directory.exists() {
            break;
        }
        missing.push(directory.to_path_buf());
        at = directory.parent();
    }
    let result = std::fs::create_dir_all(path);
    let mut journal = journal.lock();
    for directory in missing.into_iter().rev() {
        if directory.is_dir() {
            journal.push(Before::Directory(directory));
        }
    }
    result
}

/// Creates one directory exclusively and journals it only if this call created it.
pub fn create_dir(path: &Path, options: &std::fs::DirBuilder) -> std::io::Result<()> {
    let Some(journal) = current() else {
        return Err(std::io::Error::other("a write outside a check's journal"));
    };
    options.create(path)?;
    journal.lock().push(Before::Directory(path.to_path_buf()));
    Ok(())
}

/// Defers TLC-style recursive deletion until release. Restoring the journal cancels deletion.
pub fn delete_tree(path: &Path) -> std::io::Result<()> {
    let Some(journal) = current() else {
        return Err(std::io::Error::other("a write outside a check's journal"));
    };
    let aside = move_aside(path)?;
    journal
        .lock()
        .push(Before::Deleted(path.to_path_buf(), aside));
    Ok(())
}

fn move_aside(path: &Path) -> std::io::Result<PathBuf> {
    let name = path
        .file_name()
        .ok_or_else(|| std::io::Error::other("a path without a name"))?;
    let aside = (0..)
        .map(|attempt| {
            path.with_file_name(format!(
                ".{}.tla-next-deleted-{}-{attempt}",
                name.to_string_lossy(),
                std::process::id()
            ))
        })
        .find(|aside| std::fs::symlink_metadata(aside).is_err())
        .expect("a free name");
    std::fs::rename(path, &aside)?;
    Ok(aside)
}

/// Keeps the actual destination entry of Files.copy(REPLACE_EXISTING) until commit.
pub fn replace_existing(path: &Path) -> std::io::Result<()> {
    let journal =
        current().ok_or_else(|| std::io::Error::other("a write outside a check's journal"))?;
    let meta = std::fs::symlink_metadata(path)?;
    if meta.is_dir() && std::fs::read_dir(path)?.next().transpose()?.is_some() {
        return Err(ErrorKind::DirectoryNotEmpty.into());
    }
    #[cfg(windows)]
    if meta.is_file() && meta.permissions().readonly() {
        return Err(ErrorKind::PermissionDenied.into());
    }
    let aside = move_aside(path)?;
    journal
        .lock()
        .push(Before::Replaced(path.to_owned(), aside));
    Ok(())
}

/// Keeps a replaced destination as well as the source of a rename.
pub fn rename_file(from: &Path, to: &Path) -> std::io::Result<()> {
    let journal =
        current().ok_or_else(|| std::io::Error::other("a rename outside a check's journal"))?;
    let from_meta = std::fs::symlink_metadata(from)?;
    if from == to {
        return Ok(());
    }
    let mut backup = None;
    match std::fs::symlink_metadata(to) {
        Ok(target) => {
            if target.is_dir() || from_meta.is_dir() {
                return Err(std::io::Error::other("expected a file to rename"));
            }
            #[cfg(unix)]
            {
                use std::os::unix::fs::MetadataExt;
                if from_meta.dev() == target.dev() && from_meta.ino() == target.ino() {
                    return Ok(());
                }
            }
            #[cfg(windows)]
            if target.is_file() && target.permissions().readonly() {
                return Err(ErrorKind::PermissionDenied.into());
            }
            let name = to
                .file_name()
                .ok_or_else(|| std::io::Error::other("a path without a name"))?;
            for i in 0.. {
                let aside = to.with_file_name(format!(
                    ".{}.tla-next-replaced-{}-{i}",
                    name.to_string_lossy(),
                    std::process::id()
                ));
                if target.file_type().is_symlink() {
                    replace_existing(to)?;
                    break;
                }
                match std::fs::hard_link(to, &aside) {
                    Ok(()) => {
                        backup = Some(aside);
                        break;
                    }
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(_) if target.is_file() => {
                        replace_existing(to)?;
                        break;
                    }
                    Err(error) => return Err(error),
                }
            }
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(error),
    }
    if let Err(error) = std::fs::rename(from, to) {
        if let Some(aside) = backup {
            std::fs::remove_file(aside)?;
        }
        return Err(error);
    }
    let mut journal = journal.lock();
    if let Some(aside) = backup {
        journal.push(Before::Replaced(to.to_owned(), aside));
    }
    journal.push(Before::Renamed(from.to_owned(), to.to_owned()));
    Ok(())
}

fn remove_entry(path: &Path, meta: &std::fs::Metadata) -> std::io::Result<()> {
    #[cfg(windows)]
    if std::os::windows::fs::FileTypeExt::is_symlink_dir(&meta.file_type()) {
        return std::fs::remove_dir(path);
    }
    if meta.is_dir() {
        std::fs::remove_dir(path)
    } else {
        std::fs::remove_file(path)
    }
}

// TLC deletes entries in filesystem order and stops on the first failure.
fn delete_as_tlc(path: &Path) -> bool {
    let Ok(metadata) = std::fs::symlink_metadata(path) else {
        return true;
    };
    if !metadata.is_dir() {
        return remove_entry(path, &metadata).is_ok();
    }
    let Ok(entries) = std::fs::read_dir(path) else {
        return false;
    };
    for entry in entries {
        let Ok(entry) = entry else {
            return false;
        };
        if !delete_as_tlc(&entry.path()) {
            return false;
        }
    }
    std::fs::remove_dir(path).is_ok()
}

fn put_back_beside(aside: &Path, path: &Path) {
    let Ok(entries) = std::fs::read_dir(aside) else {
        return;
    };
    for entry in entries.flatten() {
        let to = path.join(entry.file_name());
        if std::fs::symlink_metadata(&to).is_err() {
            let _ = std::fs::rename(entry.path(), to);
        }
    }
    let _ = std::fs::remove_dir(aside);
}

/// Where a scope's part of its check's journal starts, for [`restore`] to go back to or
/// [`release`] to give up. The outermost scope of a check makes the check's journal and keeps it
/// as the thread's until the mark goes.
pub struct Mark {
    journal: Journal,
    at: usize,
    entered: Option<Entered>,
}

impl Drop for Mark {
    fn drop(&mut self) {
        drop(self.entered.take());
    }
}

/// Marks where a scope starts in the thread's journal, which it makes where there is none.
pub fn mark() -> Mark {
    let (journal, entered) = match current() {
        Some(journal) => (journal, None),
        None => {
            let journal = Journal::default();
            let entered = journal.enter();
            (journal, Some(entered))
        }
    };
    let at = {
        let mut kept = journal.lock();
        kept.push(Before::Mark);
        kept.len() - 1
    };
    Mark {
        journal,
        at,
        entered,
    }
}

/// A file or directory [`restore`] failed to put back, and why.
pub struct Unrestored {
    pub path: PathBuf,
    pub error: std::io::Error,
}

fn restore_file(path: &Path, bytes: &[u8], metadata: &std::fs::Metadata) -> std::io::Result<()> {
    if let Ok(current) = std::fs::metadata(path) {
        if !current.is_file() {
            return Err(std::io::Error::other("expected a file to restore"));
        }
        if current.permissions().readonly() && !metadata.permissions().readonly() {
            std::fs::set_permissions(path, metadata.permissions())?;
        }
    }
    if std::fs::read(path).as_deref().ok() != Some(bytes) {
        std::fs::write(path, bytes)?;
    }
    let current = std::fs::metadata(path)?;
    let modified = metadata.modified()?;
    if current.modified()? != modified {
        std::fs::File::options()
            .write(true)
            .open(path)?
            .set_modified(modified)?;
    }
    if current.permissions() != metadata.permissions() {
        std::fs::set_permissions(path, metadata.permissions())?;
    }
    Ok(())
}

/// Puts back what the scope wrote since `mark`, last first: a file's bytes, or no file, and no
/// directory it made, where it is empty again. What it fails to put back, it returns.
pub fn restore(mark: Mark) -> Vec<Unrestored> {
    let mut unrestored = Vec::new();
    let mut journal = mark.journal.lock();
    while journal.len() > mark.at {
        let (path, result) = match journal.pop() {
            Some(Before::File(path, Some((bytes, metadata)))) => {
                let result = restore_file(&path, &bytes, &metadata);
                (path, result)
            }
            Some(Before::File(path, None)) => {
                let result = std::fs::remove_file(&path).or_else(|error| match error.kind() {
                    ErrorKind::NotFound | ErrorKind::NotADirectory => Ok(()),
                    _ => Err(error),
                });
                (path, result)
            }
            Some(Before::LargeFile(path, backup)) => {
                let result = std::fs::File::open(&backup.0).and_then(|mut saved| {
                    let mut file = std::fs::File::create(&path)?;
                    std::io::copy(&mut saved, &mut file)?;
                    file.set_modified(saved.metadata()?.modified()?)
                });
                (path, result)
            }
            Some(Before::Directory(path)) => {
                let result = std::fs::remove_dir(&path).or_else(|error| match error.kind() {
                    std::io::ErrorKind::NotFound | std::io::ErrorKind::DirectoryNotEmpty => Ok(()),
                    _ => Err(error),
                });
                (path, result)
            }
            Some(Before::Renamed(from, to)) => {
                let result = std::fs::rename(&to, &from);
                (from, result)
            }
            Some(Before::Deleted(path, aside) | Before::Replaced(path, aside)) => {
                let result = std::fs::rename(&aside, &path);
                (path, result)
            }
            Some(Before::Mark) | None => continue,
        };
        if let Err(error) = result {
            unrestored.push(Unrestored { path, error });
        }
    }
    unrestored
}

/// Gives up what the scope kept since `mark` where it ends without a decline. A scope within
/// another leaves it for that one, which may still decline and put back what the inner one wrote;
/// the outermost scope's check lets go of all it kept.
pub fn release(mark: Mark) {
    let mut journal = mark.journal.lock();
    if mark.entered.is_some() {
        for before in journal.take() {
            if let Before::Replaced(_, aside) = before {
                let _ =
                    std::fs::symlink_metadata(&aside).and_then(|meta| remove_entry(&aside, &meta));
                continue;
            }
            if let Before::Deleted(path, aside) = before
                && !delete_as_tlc(&aside)
                && std::fs::rename(&aside, &path).is_err()
            {
                // TLC leaves undeleted entries alongside files created by the check.
                put_back_beside(&aside, &path);
            }
        }
    } else {
        journal.remove_mark(mark.at);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn directory(name: &str) -> PathBuf {
        let path =
            std::env::temp_dir().join(format!("tla-next-written-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("a directory for the test");
        path
    }

    #[test]
    fn holds_the_files_kept_since_the_last_mark() {
        let is_held = |entries: &Entries, path: &Path| {
            entries
                .befores
                .iter()
                .rev()
                .take_while(|before| !matches!(before, Before::Mark))
                .any(|before| matches!(before, Before::File(kept, _) if kept == path))
        };
        let mut random = crate::random::JavaRandom::seeded(7);
        let mut entries = Entries::default();
        for _ in 0..20_000 {
            let path = PathBuf::from(format!("out/t{}", random.next_index(30)));
            match random.next_index(20) {
                0 => entries.push(Before::Mark),
                1 => {
                    entries.pop();
                }
                2 => {
                    let at = random.next_index(entries.len() + 1);
                    entries.remove_mark(at);
                }
                3 => entries.push(Before::Directory(path)),
                4 if random.next_index(20) == 0 => {
                    entries.take();
                }
                _ => {
                    let expected = is_held(&entries, &path);
                    assert_eq!(entries.holds_file(&path), expected);
                    if !expected {
                        entries.push(Before::File(path.clone(), None));
                        assert!(
                            entries.holds_file(&Path::new("out/.").join(path.file_name().unwrap()))
                        );
                    }
                }
            }
        }
    }

    fn held(journal: &Journal) -> usize {
        journal.lock().len()
    }

    #[test]
    fn restores_a_replaced_file_across_checkpoints() {
        let directory = directory("replaced");
        let file = directory.join("checkpoint");
        let temporary = directory.join("pending");
        std::fs::write(&file, b"original").unwrap();
        let mark = mark();
        for bytes in [b"first".as_slice(), b"second"] {
            std::fs::write(&temporary, bytes).unwrap();
            keep_replacement(&file).unwrap();
            std::fs::rename(&temporary, &file).unwrap();
            assert_eq!(std::fs::read(&file).unwrap(), bytes);
        }
        assert!(restore(mark).is_empty());
        assert_eq!(std::fs::read(&file).unwrap(), b"original");
        std::fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn keeps_a_long_file_on_disk() {
        let directory = directory("long");
        let path = directory.join("dump");
        let long = std::fs::File::create(&path).unwrap();
        long.set_len(MOST_IN_MEMORY + 1).unwrap();
        let modified = std::time::UNIX_EPOCH + std::time::Duration::from_secs(1_000_000_000);
        long.set_modified(modified).unwrap();
        let mark = mark();
        keep_file(&path).unwrap();
        assert!(matches!(
            mark.journal.lock().befores.last(),
            Some(Before::LargeFile(..))
        ));
        std::fs::write(&path, "written").unwrap();
        assert!(restore(mark).is_empty());
        let restored = std::fs::metadata(&path).unwrap();
        assert_eq!(restored.len(), MOST_IN_MEMORY + 1);
        assert_eq!(restored.modified().unwrap(), modified);
        std::fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn restores_a_failed_write_beneath_a_regular_file() {
        let root = directory("not-directory");
        let parent = root.join("file");
        std::fs::write(&parent, b"original").unwrap();
        let mark = mark();
        let child = parent.join("child");
        keep_file(&child).unwrap();
        assert!(std::fs::write(&child, b"data").is_err());
        assert!(restore(mark).is_empty());
        assert_eq!(std::fs::read(parent).unwrap(), b"original");
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn a_check_that_declines_puts_back_only_its_own_writes() {
        let root = directory("interleaved");
        let (a_file, b_file) = (root.join("a"), root.join("b"));
        let (a_path, b_path) = (&a_file, &b_file);
        std::fs::write(&a_file, "a before").unwrap();
        std::fs::write(&b_file, "b before").unwrap();
        let (a_opened, a_opened_rx) = std::sync::mpsc::channel();
        let (b_done, b_done_rx) = std::sync::mpsc::channel();
        std::thread::scope(|scope| {
            let a = scope.spawn(move || {
                let mark = mark();
                keep_file(a_path).unwrap();
                std::fs::write(a_path, "a written").unwrap();
                a_opened.send(()).unwrap();
                b_done_rx.recv().unwrap();
                assert!(restore(mark).is_empty());
            });
            let b = scope.spawn(move || {
                a_opened_rx.recv().unwrap();
                let mark = mark();
                keep_file(b_path).unwrap();
                std::fs::write(b_path, "b committed").unwrap();
                release(mark);
                b_done.send(()).unwrap();
            });
            a.join().unwrap();
            b.join().unwrap();
        });
        assert_eq!(std::fs::read_to_string(&a_file).unwrap(), "a before");
        assert_eq!(std::fs::read_to_string(&b_file).unwrap(), "b committed");
        let _ = std::fs::remove_dir_all(root);
    }

    #[test]
    fn unwinding_an_outer_scope_clears_the_threads_journal() {
        let unwound = std::panic::catch_unwind(|| {
            let _outer = mark();
            panic!("unwind the check");
        });
        assert!(unwound.is_err());
        assert!(current().is_none());
    }

    #[cfg(unix)]
    #[test]
    fn a_file_that_is_not_regular_is_not_kept() {
        let mark = mark();
        let before = held(&mark.journal);
        assert!(keep_file(Path::new("/dev/zero")).is_err());
        assert_eq!(held(&mark.journal), before);
        release(mark);
    }

    #[test]
    fn a_thread_a_check_starts_writes_into_its_journal() {
        let root = directory("worker");
        let file = root.join("out");
        let mark = mark();
        let journal = current();
        std::thread::scope(|scope| {
            scope
                .spawn(|| {
                    enter(journal.as_ref(), || {
                        keep_file(&file).unwrap();
                        std::fs::write(&file, "written").unwrap();
                    });
                })
                .join()
                .unwrap();
        });
        assert!(restore(mark).is_empty());
        assert!(!file.exists());
        assert!(current().is_none());
        let _ = std::fs::remove_dir_all(root);
    }

    #[test]
    fn a_directory_is_left_to_the_write() {
        let root = directory("is-directory");
        let mark = mark();
        assert!(keep_file(&root).is_ok());
        assert!(restore(mark).is_empty());
        assert!(root.is_dir());
        let _ = std::fs::remove_dir_all(root);
    }

    #[test]
    fn a_write_outside_a_check_is_refused() {
        let root = directory("outside");
        assert!(keep_file(&root.join("out")).is_err());
        let _ = std::fs::remove_dir_all(root);
    }

    #[test]
    fn a_successful_check_lets_go_of_what_it_kept() {
        let root = directory("release");
        let file = root.join("out");
        std::fs::write(&file, "before").unwrap();
        let outer = mark();
        let journal = current().expect("the check's journal");
        let inner = mark();
        keep_file(&file).unwrap();
        std::fs::write(&file, "inner").unwrap();
        release(inner);
        assert_eq!(held(&journal), 2);
        assert!(restore(outer).is_empty());
        assert_eq!(std::fs::read_to_string(&file).unwrap(), "before");
        assert!(current().is_none());

        let outer = mark();
        let journal = current().expect("the check's journal");
        let inner = mark();
        keep_file(&file).unwrap();
        std::fs::write(&file, "kept").unwrap();
        release(inner);
        release(outer);
        assert_eq!(held(&journal), 0);
        assert!(current().is_none());
        assert_eq!(std::fs::read_to_string(&file).unwrap(), "kept");
        let _ = std::fs::remove_dir_all(root);
    }

    #[cfg(unix)]
    #[test]
    fn a_dangling_link_stays_and_its_target_goes() {
        let root = directory("dangling");
        let (link, middle, target) = (root.join("out.json"), root.join("middle"), root.join("t"));
        std::os::unix::fs::symlink("middle", &link).unwrap();
        std::os::unix::fs::symlink(&target, &middle).unwrap();
        let mark = mark();
        keep_file(&link).unwrap();
        std::fs::write(&link, "0\n").unwrap();
        assert_eq!(std::fs::read_to_string(&target).unwrap(), "0\n");
        assert!(restore(mark).is_empty());
        assert!(!target.exists());
        assert_eq!(std::fs::read_link(&link).unwrap(), Path::new("middle"));
        assert_eq!(std::fs::read_link(&middle).unwrap(), target);
        let _ = std::fs::remove_dir_all(root);
    }

    #[cfg(unix)]
    #[test]
    fn a_looping_link_is_refused() {
        let root = directory("loop");
        let link = root.join("out.json");
        std::os::unix::fs::symlink("out.json", &link).unwrap();
        let mark = mark();
        assert!(keep_file(&link).is_err());
        assert!(restore(mark).is_empty());
        assert!(std::fs::symlink_metadata(&link).is_ok());
        let _ = std::fs::remove_dir_all(root);
    }

    #[cfg(unix)]
    #[test]
    fn a_link_to_a_file_is_put_back_through_it() {
        let root = directory("link");
        let (link, target) = (root.join("out.json"), root.join("target"));
        std::fs::write(&target, "before").unwrap();
        std::os::unix::fs::symlink(&target, &link).unwrap();
        let mark = mark();
        keep_file(&link).unwrap();
        std::fs::write(&link, "written").unwrap();
        assert!(restore(mark).is_empty());
        assert!(
            std::fs::symlink_metadata(&link)
                .unwrap()
                .file_type()
                .is_symlink()
        );
        assert_eq!(std::fs::read_to_string(&target).unwrap(), "before");
        let _ = std::fs::remove_dir_all(root);
    }

    #[cfg(unix)]
    #[test]
    fn a_failure_to_put_back_is_reported() {
        let root = directory("unrestored");
        let file = root.join("out");
        let mark = mark();
        keep_file(&file).unwrap();
        std::fs::create_dir(&file).unwrap();
        let unrestored = restore(mark);
        assert_eq!(unrestored.len(), 1);
        assert_eq!(unrestored[0].path, file);
        let _ = std::fs::remove_dir_all(root);
    }

    #[test]
    fn puts_back_both_names_of_a_replaced_file_on_rollback() {
        let dir = directory("renamed");
        let from = dir.join("fingerprints");
        let to = dir.join("fingerprints.corrupted");
        std::fs::write(&from, "current").unwrap();
        std::fs::write(&to, "previous").unwrap();

        let rolled_back = mark();
        rename_file(&from, &to).unwrap();
        assert!(!from.exists());
        assert_eq!(std::fs::read(&to).unwrap(), b"current");
        assert!(restore(rolled_back).is_empty());
        assert_eq!(std::fs::read(&from).unwrap(), b"current");
        assert_eq!(std::fs::read(&to).unwrap(), b"previous");
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 2);

        let committed = mark();
        rename_file(&from, &to).unwrap();
        release(committed);
        assert_eq!(std::fs::read(&to).unwrap(), b"current");
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 1);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_deleted_tree_comes_back_on_a_decline_and_goes_once_the_check_ends() {
        let root = directory("deleted");
        let states = root.join("states");
        std::fs::create_dir_all(states.join("run")).unwrap();
        std::fs::write(states.join("run/trace"), "trace").unwrap();
        let declined = mark();
        delete_tree(&states).unwrap();
        assert!(!states.exists());
        create_dir_all(&states.join("new")).unwrap();
        assert!(restore(declined).is_empty());
        assert_eq!(
            std::fs::read_to_string(states.join("run/trace")).unwrap(),
            "trace"
        );
        assert!(!states.join("new").exists());
        let ended = mark();
        delete_tree(&states).unwrap();
        release(ended);
        assert_eq!(std::fs::read_dir(&root).unwrap().count(), 0);
        let _ = std::fs::remove_dir_all(root);
    }

    #[cfg(unix)]
    #[test]
    fn what_a_deleted_tree_keeps_goes_back_beside_a_new_one() {
        use std::os::unix::fs::PermissionsExt;
        let root = directory("kept-beside");
        let states = root.join("states");
        let kept = states.join("old/kept");
        std::fs::create_dir_all(&kept).unwrap();
        std::fs::write(kept.join("trace"), "trace").unwrap();
        std::fs::set_permissions(&kept, std::fs::Permissions::from_mode(0o555)).unwrap();
        let ended = mark();
        delete_tree(&states).unwrap();
        create_dir_all(&states.join("new")).unwrap();
        std::fs::write(states.join("new/trace"), "new").unwrap();
        release(ended);
        if states.join("old").exists() {
            assert_eq!(
                std::fs::read_to_string(kept.join("trace")).unwrap(),
                "trace"
            );
            std::fs::set_permissions(&kept, std::fs::Permissions::from_mode(0o755)).unwrap();
        }
        assert_eq!(
            std::fs::read_to_string(states.join("new/trace")).unwrap(),
            "new"
        );
        assert_eq!(std::fs::read_dir(&root).unwrap().count(), 1);
        let _ = std::fs::remove_dir_all(root);
    }
}
