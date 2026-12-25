use std::path::{Path, PathBuf};
use std::time::SystemTime;

use tla_engine::search::Advice;
use tla_front::report::ModuleOrigin;

use crate::files::FileDescriber;
use crate::host_path::Platform;
use crate::overlay::FileOperation;
use crate::resolve;
use crate::zone::{Zone, parse_rule};

/// The machine TLC's banner describes.
pub struct Machine {
    /// The kernel's name and release, as Node's os.type() and os.release() give them, and the
    /// architecture, as Node's process.arch names it.
    pub system: String,
    pub release: String,
    pub arch: String,
    pub cores: usize,
    pub memory_megabytes: u64,
    pub pid: u32,
}

/// What names the files of a spec's modules as TLC prints them: the spec, the directories TLC
/// finds its modules in, the JVM's temporary directory and -metadir where the launch sets them, and
/// the tla2tools.jar on the class path, which TLC copies the standard modules from.
pub struct Files<'a> {
    /// The execution boundary's explicit reference choice, independent of class absence.
    pub parent_runtime: tla_front::model::ParentRuntime,
    pub java_profile: tla_front::model::JavaProfile,
    pub spec: &'a Path,
    /// The spec as TLC was given it, without `.tla`, which SANY names it by.
    pub main_file: &'a str,
    /// The directories in TLC's order (`get_module_directories`), the working directory as "".
    pub directories: &'a [String],
    pub temporary: Option<&'a str>,
    pub metadir: Option<&'a str>,
    pub jar: Option<&'a str>,
    pub is_174: bool,
    /// The modules of TLC's post conditions, which SANY parses with the spec
    /// (`ModelOptions::root_extendees`).
    pub root_extendees: &'a [&'a str],
    /// Lines the model's lowering reads at the end of the root module, before its `====`: the
    /// definitions of the command line's `-inv` invariants (`insert_before_module_end`).
    pub appended: &'a str,
    pub runtime: tla_front::model::RuntimeOptions<'a>,
    /// What -suppressMessages and -messagesAsErrors make of SANY's linter's warnings.
    pub lint_codes: tla_front::report::LintCodes,
    /// The Java frames below `SANY.parse` of the program that runs SANY
    /// (`ReportOptions::sany_callers`).
    pub sany_callers: Option<&'a [&'a str]>,
}

/// The path TLC prints for the file it parses a module from, by the module's name and origin.
pub type FileDescription<'h> = Box<dyn Fn(&str, ModuleOrigin) -> Result<String, String> + 'h>;

/// What is at a path: nothing the system can follow to, a file, a directory, or anything else, such
/// as a FIFO, which TLC reads as a file and tlapm's loader can't.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileKind {
    Absent,
    File,
    Directory,
    Other,
}

impl FileKind {
    /// Whether TLC reads what is there as a file.
    pub fn is_read_by_tlc(self) -> bool {
        matches!(self, FileKind::File | FileKind::Other)
    }
}

/// An entry of a directory, with when it was last modified, in milliseconds since the epoch as
/// Node's `mtimeMs` gives it.
#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    pub name: String,
    pub modified: f64,
}

pub(crate) fn same_file(first: &Path, second: &Path) -> std::io::Result<bool> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let a = std::fs::metadata(first)?;
        let b = std::fs::metadata(second)?;
        Ok(a.dev() == b.dev() && a.ino() == b.ino())
    }
    #[cfg(windows)]
    {
        Ok(file_id(first)? == file_id(second)?)
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (first, second);
        Err(std::io::ErrorKind::Unsupported.into())
    }
}

#[cfg(windows)]
fn file_id(path: &Path) -> std::io::Result<[u64; 3]> {
    use std::ffi::c_void;
    use std::os::windows::{fs::OpenOptionsExt, io::AsRawHandle};
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetFileInformationByHandleEx(
            handle: *mut c_void,
            class: i32,
            info: *mut c_void,
            len: u32,
        ) -> i32;
    }
    let file = std::fs::File::options().access_mode(0x80).open(path)?;
    // FILE_ID_INFO has the 64-bit volume serial number followed by the 128-bit file ID.
    let mut id = [0u64; 3];
    let ok = unsafe {
        GetFileInformationByHandleEx(
            file.as_raw_handle(),
            18,
            id.as_mut_ptr().cast(),
            std::mem::size_of_val(&id) as u32,
        )
    };
    if ok == 0 {
        Err(std::io::Error::last_os_error())
    } else {
        Ok(id)
    }
}

pub fn is_directory_there<H: Host + ?Sized>(host: &H, path: &Path) -> bool {
    let text = path.to_string_lossy();
    host.platform()
        .last_separator(&text)
        .is_none_or(|end| host.is_file(Path::new(&text[..end.max(1)])))
}

/// Writes the file in place of what it holds, which a decline puts back where the host can keep it.
pub fn replace_file(host: &dyn Host, path: &Path, bytes: &[u8]) -> bool {
    host.keep_file(path);
    host.write_file(path, bytes, false)
}

/// The text as Java's UTF-8 decoder reads it. Like Rust's, it replaces each malformed part with one
/// U+FFFD, but it takes an encoded surrogate, whole or cut short, for one part.
pub fn decode_text(bytes: Vec<u8>) -> String {
    let bytes = match String::from_utf8(bytes) {
        Ok(text) => return text,
        Err(error) => error.into_bytes(),
    };
    let is_continuation = |byte: Option<&u8>| byte.is_some_and(|byte| byte & 0xc0 == 0x80);
    let mut text = String::with_capacity(bytes.len());
    let mut start = 0;
    let mut at = 0;
    while at < bytes.len() {
        if bytes[at] == 0xed && matches!(bytes.get(at + 1), Some(0xa0..=0xbf)) {
            text.push_str(&String::from_utf8_lossy(&bytes[start..at]));
            text.push('\u{fffd}');
            at += if is_continuation(bytes.get(at + 2)) {
                3
            } else {
                2
            };
            start = at;
        } else {
            at += 1;
        }
    }
    text.push_str(&String::from_utf8_lossy(&bytes[start..]));
    text
}

#[cfg(unix)]
pub(crate) use crate::stream::wait_for_input;

#[cfg(not(unix))]
pub(crate) fn wait_for_input(_error: &std::io::Error) -> bool {
    false
}

struct HostWriter<'a, H: ?Sized> {
    host: &'a H,
    path: PathBuf,
}

impl<H: Host + ?Sized> std::io::Write for HostWriter<'_, H> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        if self.host.write_file(&self.path, bytes, true) {
            Ok(bytes.len())
        } else {
            Err(std::io::Error::other("host write failed"))
        }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

pub trait Host {
    /// The rules the host names its files by, which the engine as WebAssembly learns from
    /// JavaScript.
    fn platform(&self) -> Platform {
        Platform::NATIVE
    }
    /// What is at the path, which TLC's resolver takes for found unless it is absent.
    fn kind(&self, path: &Path) -> FileKind;
    fn is_file(&self, path: &Path) -> bool {
        self.kind(path) != FileKind::Absent
    }
    /// The path with its links followed and `.` and `..` resolved, as the system resolves them.
    fn real_path(&self, path: &Path) -> Option<PathBuf>;
    /// The working directory, which TLC's resolver searches as "".
    fn current_dir(&self) -> PathBuf;
    /// The JVM's default `java.io.tmpdir`.
    fn temp_dir(&self) -> PathBuf;
    fn read_text(&self, path: &Path) -> Option<String>;
    fn read_bytes(&self, path: &Path) -> Option<Vec<u8>>;
    /// A module's text: `<name>.tla` in the first of the directories that has it, or that path
    /// where TLC finds it there but can't read it, as a directory (`FileUtil.toIStream`).
    fn load_module(&self, directories: &[&Path], name: &str) -> Result<Option<String>, PathBuf>;
    /// The Java override TLC loads for a module: `<name>.class` in the first of the directories
    /// that has it, by the path TLC's resolver makes for it, and its bytes; none where TLC can't
    /// read that file.
    fn load_class(&self, directories: &[&Path], name: &str) -> Option<(PathBuf, Vec<u8>)>;
    /// Explicit supported reference-runtime choice, never an ambient JVM probe.
    /// A generic host supplies no parent-runtime witness.
    fn modeled_parent_runtime(&self, _is_java_launch: bool) -> tla_front::model::ParentRuntime {
        tla_front::model::ParentRuntime::Unknown
    }

    fn class_origin(&self, _directories: &[&Path], _name: &str) -> tla_front::model::ClassOrigin {
        tla_front::model::ClassOrigin::Unknown
    }
    fn get_file_describer<'h>(&'h self, files: &Files) -> FileDescription<'h>;
    fn get_variable(&self, name: &str) -> Option<String>;
    fn now(&self) -> SystemTime;
    fn zone(&self) -> &Zone;
    /// The zone's id, as the JVM takes it from `TZ` or else `/etc/localtime`, where the host knows
    /// it. One with only an offset knows none but UTC's.
    fn zone_id(&self) -> Option<String> {
        self.zone().is_utc().then(|| "UTC".to_owned())
    }
    fn machine(&self) -> &Machine;
    fn online_processors(&self) -> usize {
        self.machine().cores
    }
    /// Whether the host holds everything the check has read so far. A host that answers what it
    /// lacks once the check returns has the check stop before it searches.
    fn is_complete(&self) -> bool {
        true
    }
    /// Whether the host answers for several specs in one run, each from its own directories. A
    /// host that names a module only by its name can't.
    fn is_checking_several(&self) -> bool {
        true
    }
    /// What the host tells the system of the search's large regions of memory
    /// (`Settings::large_region_advice`).
    fn large_region_advice(&self) -> Option<Advice> {
        None
    }
    /// Writes the bytes to the file at the path, after what it holds where `is_appended`, and in
    /// place of it otherwise, such as `-dump`'s; whether it could. A host that writes no files
    /// leaves the check to decline what writes one.
    fn write_file(&self, _path: &Path, _bytes: &[u8], _is_appended: bool) -> bool {
        false
    }
    /// Opens a writer, truncating the destination. A host without an OS error returns Err(None).
    fn create_file(
        &self,
        path: &Path,
    ) -> Result<Box<dyn std::io::Write + '_>, Option<std::io::Error>> {
        if self.write_file(path, &[], false) {
            Ok(Box::new(HostWriter {
                host: self,
                path: path.to_owned(),
            }))
        } else {
            Err(None)
        }
    }

    fn write_snapshot(&self, _graph: &Path, path: &Path, bytes: &[u8]) -> std::io::Result<()> {
        if self.write_file(path, bytes, false) {
            Ok(())
        } else {
            Err(std::io::Error::other("host snapshot write failed"))
        }
    }

    fn keep_file(&self, path: &Path) -> bool {
        !self.is_file_system() || tla_values::written::keep_file(path).is_ok()
    }
    /// Says, before the check searches, a file it may write after it, so that a host that answers
    /// what it lacks once the check returns knows it before then.
    fn prepare_write(&self, _path: &Path) {}
    /// Why Java's `FileInputStream`, or its `FileOutputStream` where `is_written`, can't open the
    /// file, as its FileNotFoundException words it after the path, such as `No such file or
    /// directory`; none where it can, or where the host doesn't know. A file opened to be written
    /// is created, as Java creates it.
    fn open_failure(&self, _path: &Path, _is_written: bool) -> Option<String> {
        None
    }
    /// Whether the host can write the file: TLC writes a JSON dump into the directories it makes
    /// and a `tlc` one into the directory that holds it, and fails where it can't.
    fn can_write(&self, path: &Path) -> bool {
        is_directory_there(self, path)
    }
    /// The entries of a directory, in no particular order, as tlapm's command line reads its
    /// cache's history. A host that answers none of these, nor the operations below, writes no
    /// cache, and the command declines.
    fn list_directory(&self, _path: &Path) -> Option<Vec<Entry>> {
        None
    }
    /// Whether the entry exists, including a dangling link (Node's glob uses lstat).
    fn glob_entry_exists(&self, _path: &Path) -> Option<bool> {
        None
    }
    /// A glob descends only into directory entries that are not symbolic links.
    fn glob_entries(&self, _path: &Path) -> Option<Vec<(String, std::fs::FileType)>> {
        None
    }
    /// Applies an operation on the files tlapm's command line held back until its run ended;
    /// whether it could.
    fn apply(&self, _operation: &FileOperation) -> bool {
        false
    }
    fn apply_staged(&self, operation: &FileOperation) -> bool {
        self.apply(operation)
    }
    /// Whether the check may read and write the machine's files, as the Json module's operators
    /// do (`Settings::json_files`).
    fn is_file_system(&self) -> bool {
        true
    }
    /// Whether std::fs operates on this host's files directly, including during a staged check.
    fn has_direct_file_access(&self) -> bool {
        false
    }
    /// For a host that answers for the files itself, the bytes of a file the spec reads, as the
    /// Json module's operators do, or none where there is none; it learns of one it hasn't read
    /// yet, which it reads before the check runs again.
    fn read_spec_file(&self, _path: &str) -> Option<Vec<u8>> {
        None
    }
    /// The files the spec reads that the host has read (`read_spec_file`), each with its bytes, or
    /// none where there is none.
    fn spec_files_read(&self) -> Vec<(String, Option<Vec<u8>>)> {
        Vec::new()
    }
    /// Whether the run's standard input is a terminal. A host without an input has none.
    fn is_input_terminal(&self) -> bool {
        false
    }
    fn read_stdin(&self) -> Option<Vec<u8>> {
        None
    }
    /// The next line of the run's standard input, without the carriage return or line feed that
    /// ends it, and whether one ended it; none once the input has ended with nothing more.
    fn read_line(&self) -> Option<(Vec<u8>, bool)> {
        None
    }
    /// Whether the caller reads the outcome (`Outcome`), as only the library's check does: then the
    /// check keeps the spec's prints and each printed state, with its variables as plain data too.
    /// Otherwise it keeps neither, so that a search that prints much holds none of it.
    fn is_plain(&self) -> bool {
        false
    }
}

/// The file system and the process the binary runs in, and the advice the binary gives the system
/// of the search's large regions, such as Linux's huge pages.
pub struct SystemHost {
    zone: Zone,
    machine: Machine,
    temporary: Option<PathBuf>,
    large_region_advice: Option<Advice>,
}

impl SystemHost {
    /// The environment variable in which the npm package's CLI describes the machine to the binary
    /// it becomes: the release, cores, memory in megabytes, time zone as a POSIX TZ rule, or empty
    /// for the system's, and temporary directory, a line each. JavaScript knows a macOS release and
    /// time zones without tzdata, and answers for cores and the temporary directory in its own way.
    pub const DESCRIPTION_VARIABLE: &str = "TLA_NEXT_MACHINE";

    /// The host as `DESCRIPTION_VARIABLE`'s value describes it, or as it was for another value.
    pub fn described(mut self, description: &str) -> Self {
        let lines: Vec<&str> = description.splitn(5, '\n').collect();
        if let [release, cores, memory, zone, temporary] = lines[..]
            && let (Ok(cores), Ok(memory)) = (cores.parse(), memory.parse())
            && let rule = parse_rule(zone)
            && (rule.is_some() || zone.is_empty())
        {
            self.machine.release = release.to_owned();
            self.machine.cores = usize::max(cores, 1);
            self.machine.memory_megabytes = memory;
            if let Some(rule) = rule {
                self.zone = Zone::from_rule(rule);
            }
            self.temporary = Some(temporary.into());
        }
        self
    }

    pub fn new(large_region_advice: Option<Advice>) -> Self {
        let system = read_trimmed("/proc/sys/kernel/ostype").unwrap_or_else(|| {
            match std::env::consts::OS {
                "macos" => "Darwin",
                "windows" => "Windows_NT",
                "linux" => "Linux",
                other => other,
            }
            .into()
        });
        let arch = match std::env::consts::ARCH {
            "x86_64" => "x64",
            "aarch64" => "arm64",
            other => other,
        };
        SystemHost {
            zone: Zone::local(),
            machine: Machine {
                system,
                release: read_trimmed("/proc/sys/kernel/osrelease").unwrap_or_default(),
                arch: arch.into(),
                cores: std::thread::available_parallelism().map_or(1, usize::from),
                memory_megabytes: get_memory_megabytes(),
                pid: std::process::id(),
            },
            temporary: None,
            large_region_advice,
        }
    }
}

impl Host for SystemHost {
    fn has_direct_file_access(&self) -> bool {
        true
    }

    fn is_input_terminal(&self) -> bool {
        use std::io::IsTerminal as _;
        std::io::stdin().is_terminal()
    }

    fn read_stdin(&self) -> Option<Vec<u8>> {
        use std::io::Read as _;
        let mut bytes = Vec::new();
        loop {
            match std::io::stdin().lock().read_to_end(&mut bytes) {
                Ok(_) => return Some(bytes),
                Err(error) if wait_for_input(&error) => {}
                Err(_) => return None,
            }
        }
    }

    fn read_line(&self) -> Option<(Vec<u8>, bool)> {
        use std::io::Read as _;
        let mut line = Vec::new();
        for byte in std::io::stdin().lock().bytes() {
            match byte {
                Ok(b'\n' | b'\r') => return Some((line, true)),
                Ok(byte) => line.push(byte),
                Err(error) if wait_for_input(&error) => {}
                Err(_) => break,
            }
        }
        (!line.is_empty()).then_some((line, false))
    }

    fn modeled_parent_runtime(&self, is_java_launch: bool) -> tla_front::model::ParentRuntime {
        if is_java_launch {
            tla_front::model::ParentRuntime::Unknown
        } else {
            tla_front::model::ParentRuntime::ModeledTlcMasterJdk21
        }
    }

    fn kind(&self, path: &Path) -> FileKind {
        match std::fs::metadata(path) {
            Ok(metadata) if metadata.is_dir() => FileKind::Directory,
            Ok(metadata) if metadata.is_file() => FileKind::File,
            Ok(_) => FileKind::Other,
            Err(_) => FileKind::Absent,
        }
    }

    fn real_path(&self, path: &Path) -> Option<PathBuf> {
        std::fs::canonicalize(path).ok()
    }

    fn current_dir(&self) -> PathBuf {
        std::env::current_dir().unwrap_or_default()
    }

    fn temp_dir(&self) -> PathBuf {
        self.temporary.clone().unwrap_or_else(std::env::temp_dir)
    }

    fn read_text(&self, path: &Path) -> Option<String> {
        std::fs::read(path).ok().map(decode_text)
    }

    fn write_file(&self, path: &Path, bytes: &[u8], is_appended: bool) -> bool {
        std::fs::OpenOptions::new()
            .create(true)
            .write(true)
            .append(is_appended)
            .truncate(!is_appended)
            .open(path)
            .and_then(|mut file| std::io::Write::write_all(&mut file, bytes))
            .is_ok()
    }

    fn create_file(
        &self,
        path: &Path,
    ) -> Result<Box<dyn std::io::Write + '_>, Option<std::io::Error>> {
        Ok(Box::new(std::fs::File::create(path).map_err(Some)?))
    }

    fn write_snapshot(&self, graph: &Path, path: &Path, bytes: &[u8]) -> std::io::Result<()> {
        use tla_values::written;
        let source = std::fs::metadata(graph)?;
        if !source.is_file() {
            return Err(std::io::Error::other("cannot snapshot a special file"));
        }
        let mark = written::mark();
        let result = (|| {
            match std::fs::symlink_metadata(path) {
                Ok(meta) if meta.is_file() && same_file(graph, path)? => {
                    return Err(std::io::Error::other(
                        "graph and snapshot are the same file",
                    ));
                }
                Ok(_) => written::replace_existing(path)?,
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                Err(error) => return Err(error),
            }
            written::keep_file(path)?;
            let mut options = std::fs::File::options();
            options.write(true).create_new(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
                options.mode(source.permissions().mode());
            }
            std::io::Write::write_all(&mut options.open(path)?, bytes)?;
            // DotStateWriter reopens the copied file to append its closing ranks and legend.
            std::fs::File::options().append(true).open(path).map(|_| ())
        })();
        written::release(mark);
        result
    }

    fn read_bytes(&self, path: &Path) -> Option<Vec<u8>> {
        std::fs::read(path).ok()
    }

    // The JVM opens a directory and then refuses it (`fileOpen` in io_util_md.c); otherwise it
    // words the system's error as the C library does, which Rust's error repeats before its code.
    fn open_failure(&self, path: &Path, is_written: bool) -> Option<String> {
        if std::fs::metadata(path).is_ok_and(|metadata| metadata.is_dir()) {
            return Some("Is a directory".into());
        }
        let opened = std::fs::OpenOptions::new()
            .read(!is_written)
            .write(is_written)
            .create(is_written)
            .truncate(is_written)
            .open(path);
        let code = opened.err()?.raw_os_error()?;
        let text = std::io::Error::from_raw_os_error(code).to_string();
        text.strip_suffix(&format!(" (os error {code})"))
            .map(String::from)
    }

    fn list_directory(&self, path: &Path) -> Option<Vec<Entry>> {
        std::fs::read_dir(path)
            .ok()?
            .map(|entry| {
                let entry = entry.ok()?;
                Some(Entry {
                    name: entry.file_name().to_string_lossy().into_owned(),
                    modified: get_modified(&entry.path())?,
                })
            })
            .collect()
    }

    fn glob_entry_exists(&self, path: &Path) -> Option<bool> {
        Some(std::fs::symlink_metadata(path).is_ok())
    }

    fn glob_entries(&self, path: &Path) -> Option<Vec<(String, std::fs::FileType)>> {
        let Ok(entries) = std::fs::read_dir(path) else {
            return Some(Vec::new());
        };
        entries
            .map(|entry| {
                let entry = entry.ok()?;
                Some((
                    entry.file_name().into_string().ok()?,
                    entry.file_type().ok()?,
                ))
            })
            .collect()
    }

    fn apply(&self, operation: &FileOperation) -> bool {
        match operation {
            FileOperation::MakeDirectory(path) => std::fs::create_dir_all(path).is_ok(),
            FileOperation::Write(path, bytes) => self.write_file(path, bytes, false),
            FileOperation::Remove(path) => match std::fs::symlink_metadata(path) {
                Err(_) => true,
                Ok(metadata) if metadata.is_dir() => std::fs::remove_dir_all(path).is_ok(),
                Ok(_) => std::fs::remove_file(path).is_ok(),
            },
            FileOperation::Rename(from, to) => std::fs::rename(from, to).is_ok(),
            FileOperation::Copy(from, to) => {
                let copy = || -> std::io::Result<()> {
                    std::fs::copy(from, to)?;
                    let modified = std::fs::metadata(from)?.modified()?;
                    std::fs::File::options()
                        .write(true)
                        .open(to)?
                        .set_modified(modified)
                };
                copy().is_ok()
            }
        }
    }

    fn apply_staged(&self, operation: &FileOperation) -> bool {
        use tla_values::written;

        match operation {
            FileOperation::MakeDirectory(path) => written::create_dir_all(path).is_ok(),
            FileOperation::Write(path, _) | FileOperation::Copy(_, path) => {
                written::keep_file(path).is_ok() && self.apply(operation)
            }
            FileOperation::Remove(path) => match std::fs::symlink_metadata(path) {
                Ok(_) => written::delete_tree(path).is_ok(),
                Err(error) => error.kind() == std::io::ErrorKind::NotFound,
            },
            FileOperation::Rename(from, to) => written::rename_file(from, to).is_ok(),
        }
    }

    fn load_module(&self, directories: &[&Path], name: &str) -> Result<Option<String>, PathBuf> {
        resolve::load_module(self, directories, name)
    }

    fn load_class(&self, directories: &[&Path], name: &str) -> Option<(PathBuf, Vec<u8>)> {
        resolve::load_class(self, directories, name)
    }

    fn class_origin(&self, directories: &[&Path], name: &str) -> tla_front::model::ClassOrigin {
        use tla_front::model::ClassOrigin;
        for directory in directories {
            match std::fs::symlink_metadata(directory.join(format!("{name}.class"))) {
                Ok(_) => return ClassOrigin::Present,
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                Err(_) => return ClassOrigin::Unknown,
            }
        }
        ClassOrigin::Absent
    }

    fn get_file_describer<'h>(&'h self, files: &Files) -> FileDescription<'h> {
        let describer = FileDescriber::new(files, self);
        Box::new(move |name, origin| describer.describe(name, origin))
    }

    fn get_variable(&self, name: &str) -> Option<String> {
        std::env::var(name).ok()
    }

    fn now(&self) -> SystemTime {
        std::env::var("TLA_NEXT_TEST_NOW")
            .ok()
            .and_then(|milliseconds| milliseconds.parse().ok())
            .map_or_else(SystemTime::now, |milliseconds| {
                std::time::UNIX_EPOCH + std::time::Duration::from_millis(milliseconds)
            })
    }

    fn zone_id(&self) -> Option<String> {
        let link = std::fs::read_link(crate::zone::LOCAL).ok();
        let link = link.as_ref().and_then(|link| link.to_str());
        crate::zone::get_id(crate::zone::get_variable().as_deref(), link, &self.zone)
    }

    fn zone(&self) -> &Zone {
        &self.zone
    }

    fn machine(&self) -> &Machine {
        &self.machine
    }

    #[cfg(target_os = "linux")]
    fn online_processors(&self) -> usize {
        // sysconf(_SC_NPROCESSORS_ONLN) counts all online CPUs, even under a process quota.
        let count = std::fs::read_to_string("/proc/stat").ok().map(|stats| {
            stats
                .lines()
                .filter_map(|line| line.strip_prefix("cpu"))
                .filter(|rest| rest.starts_with(|c: char| c.is_ascii_digit()))
                .count()
        });
        count.filter(|&n| n > 0).unwrap_or(self.machine.cores)
    }

    fn large_region_advice(&self) -> Option<Advice> {
        self.large_region_advice
    }
}

/// `statSync(path).mtimeMs`: seconds and nanoseconds since the epoch as a double of milliseconds.
fn get_modified(path: &Path) -> Option<f64> {
    let since = std::fs::metadata(path)
        .ok()?
        .modified()
        .ok()?
        .duration_since(std::time::UNIX_EPOCH)
        .ok()?;
    Some(since.as_secs() as f64 * 1e3 + f64::from(since.subsec_nanos()) / 1e6)
}

fn read_trimmed(path: &str) -> Option<String> {
    std::fs::read_to_string(path)
        .ok()
        .map(|text| text.trim().to_string())
}

fn get_memory_megabytes() -> u64 {
    std::fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|info| {
            let line = info.lines().find(|line| line.starts_with("MemTotal:"))?;
            line.split_whitespace().nth(1)?.parse::<u64>().ok()
        })
        .map_or(0, |kilobytes| kilobytes / 1024)
}

#[cfg(test)]
mod text_tests {
    use super::decode_text;

    // As InputStreamReader decoded each with JDK 21.
    #[test]
    fn replaces_what_is_not_utf_8_as_java_does() {
        for (bytes, text) in [
            (&b"caf\xe9 \xff\xfe"[..], "caf\u{fffd} \u{fffd}\u{fffd}"),
            (b"a\xed\xa0\x80b", "a\u{fffd}b"),
            (b"a\xed\xa0b", "a\u{fffd}b"),
            (b"\xed\xbf", "\u{fffd}"),
            (b"\xed\x9f\xbf\xed", "\u{d7ff}\u{fffd}"),
            (b"\xe2\x82b\xf0\x9f\x98", "\u{fffd}b\u{fffd}"),
            (b"\xc0\x80", "\u{fffd}\u{fffd}"),
        ] {
            assert_eq!(decode_text(bytes.to_vec()), text, "{bytes:x?}");
        }
    }
}

#[cfg(test)]
mod parent_runtime_tests {
    use super::{Host, SystemHost};
    use tla_front::model::ParentRuntime;

    #[test]
    fn native_reference_choice_does_not_attribute_explicit_java_launches() {
        let host = SystemHost::new(None);
        assert_eq!(
            host.modeled_parent_runtime(false),
            ParentRuntime::ModeledTlcMasterJdk21
        );
        assert_eq!(host.modeled_parent_runtime(true), ParentRuntime::Unknown);
    }
}

#[cfg(test)]
mod description_tests {
    use std::path::Path;

    use super::{Host, SystemHost};

    #[test]
    fn a_description_replaces_what_the_system_says() {
        let host = SystemHost::new(None).described("24.1\n3\n512\n<-0300>3:00\n/tmp/a\nb");
        let machine = host.machine();
        assert_eq!(
            (
                &*machine.release,
                machine.cores,
                machine.memory_megabytes,
                machine.pid
            ),
            ("24.1", 3, 512, std::process::id())
        );
        assert_eq!(host.temp_dir(), Path::new("/tmp/a\nb"));
        assert_eq!(host.zone().offset(0), -10_800);
        let host = SystemHost::new(None).described("24.1\n3\n512\n\n/tmp");
        assert_eq!(host.zone(), SystemHost::new(None).zone());
        assert_eq!(host.temp_dir(), Path::new("/tmp"));
    }

    #[test]
    fn another_description_changes_nothing() {
        for description in [
            "",
            "24.1\n3\n512\n<-0300>3:00",
            "24.1\nx\n512\n<-0300>3:00\n/tmp",
        ] {
            let host = SystemHost::new(None).described(description);
            assert_eq!(
                host.machine().release,
                SystemHost::new(None).machine().release
            );
            assert_eq!(host.temp_dir(), std::env::temp_dir());
        }
    }
}
