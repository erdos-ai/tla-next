//! The native binary's check, in-process, for the library and the CLI of `dist/`:
//! `checkSources(args, known, machine)` checks the spec the TLC command line `args` names as the
//! binary does, reading its files from what JavaScript knows (`sources`), and returns one of:
//!
//! - `{ kind: "checked", exitCode, out, err, thrown, outcome, writes, files }`, what the binary
//!   prints to stdout and stderr, its exit code, what the check found where it searched, as the
//!   library reports it (`get_outcome`), or else, where it stopped before it searched, the error the
//!   library throws (`get_thrown`), each file the library's check wrote, in order, as
//!   `{ path, bytes, isAppended }`, and the operations on the files tlapm's command line held back
//!   until its run ended, in the order JavaScript applies them (`files.rs`);
//! - `{ kind: "needed", keys }`, what the check reads that isn't known yet (`sources`). It asks for
//!   everything before it searches or proves, so a round never does either; tlapm's command line
//!   learns whether the history's new directory, named by the time, is there from the history's
//!   entries, and asks for it alone where a run of the same second left one;
//! - `{ kind: "declined", reason, wasmStack }`, where the binary prints `not native yet`, without what it
//!   printed before, or where the library's check can't throw the error TLC reports as TLC does.
//!
//! The CLI answers for the machine's files, which the check finds as the binary does: `stat:<path>`,
//! `"file"`, `"directory"` or `"other"` where the system finds something at the path,
//! `bytes:<path>`, the bytes of a file there as a Uint8Array, `realpath:<path>`, its path with its
//! links followed, `cwd`, the working directory, and `tmpdir`, the system's temporary directory.
//! tlapm's command line also reads `entries:<path>`, a directory's entries, each as its `mtimeMs`
//! and its name, each ended by a NUL. The library has no files: it answers `text:<path>` for the
//! spec and its configuration, `module:<name>`, `class:<name>`, and `read:<path>` for a file the
//! spec reads, as the Json module's operators do, through `readFile`.
//!
//! `resolveFiles(args, given, request, known)` answers, through the same keys, what the CLI's
//! TypeScript check asks of where TLC finds the files of the spec `given` on the command line
//! `args` (`resolve_files`). `machine` gives what TLC's banner and dates describe, and what the
//! check may use of it:
//! `[system, release, arch, cores, memoryMegabytes, pid, now, zone, variables, isLibrary]`, with
//! `now` in milliseconds since the epoch, `zone` a POSIX TZ rule or empty for the system's zone, `variables` the environment's
//! `[name, value]` pairs the check reads, and `isLibrary` whether the library's check runs it: the
//! library answers for files itself, so the Json module's operators don't touch the machine's, and
//! it reads each printed state's plain data, which the CLI doesn't, so only it has the check write
//! them.

mod progress;

use std::cell::RefCell;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use tla_engine::clock::Instant;
use tla_front::errors::SanyError;
use tla_front::standard_builtins::REPLACEABLE_TLC_MODULES;
use tla_next_check::host_path::Platform;
use tla_next_check::resolve::{self, Config, Resolved};
use tla_next_check::zone::{Zone, parse_rule};
use tla_next_check::{
    Entry, FileDescriber, FileDescription, FileKind, FileOperation, Files, Host, Machine, Outcome,
    Output, Thrown, is_directory_there,
};

use crate::files::{get_journal, parse_entries};
use crate::hooks::HookResult;
use crate::sources::{Sources, get_strings, get_text};
use crate::value::HostValue;

const NOT_NATIVE: &str = "tla-next: not native yet: ";

const ZONE_PATH: &str = "realpath:/etc/localtime";

struct SourcesHost {
    sources: Sources,
    machine: Machine,
    now: SystemTime,
    started: Instant,
    zone: Zone,
    variables: Vec<(String, String)>,
    is_library: bool,
    writes: RefCell<Vec<(String, Vec<u8>, bool)>>,
    files: RefCell<Vec<FileOperation>>,
}

impl SourcesHost {
    fn is_writable(&self, path: &Path) -> bool {
        self.get(format!("writable:{}", path.display())).is_some()
    }

    fn get(&self, key: String) -> Option<String> {
        self.sources.get(key)
    }

    /// The zone's id from what JavaScript answered alone, as WebAssembly must take it. It can't
    /// look for another zone's file than UTC's or GMT's.
    fn get_answered_zone_id(&self) -> Option<String> {
        let sources = &self.sources;
        let variable = sources.get_answered("variable:TZ");
        tla_next_check::zone::read_id(variable, sources.get_answered(ZONE_PATH)).or_else(|| {
            if sources.is_answered_absent(ZONE_PATH) && self.zone.is_utc() {
                return Some("GMT".to_owned());
            }
            let local = sources.get_answered_bytes("bytes:/etc/localtime")?;
            ["UTC", "GMT"]
                .into_iter()
                .find(|id| {
                    let key = format!("bytes:/usr/share/zoneinfo/{id}");
                    sources.get_answered_bytes(&key) == Some(local)
                })
                .map(str::to_owned)
        })
    }
}

impl Host for SourcesHost {
    fn modeled_parent_runtime(&self, is_java_launch: bool) -> tla_front::model::ParentRuntime {
        if is_java_launch && !self.is_library {
            tla_front::model::ParentRuntime::Unknown
        } else {
            tla_front::model::ParentRuntime::ModeledTlcMasterJdk21
        }
    }

    fn platform(&self) -> Platform {
        if self.is_library || !cfg!(target_arch = "wasm32") {
            return Platform::NATIVE;
        }
        self.get("platform".to_string())
            .map_or(Platform::NATIVE, |name| Platform::from_node(&name))
    }

    fn kind(&self, path: &Path) -> FileKind {
        let path = path.display();
        if self.is_library {
            return match self.get(format!("text:{path}")) {
                Some(_) => FileKind::File,
                None => FileKind::Absent,
            };
        }
        let _ = self.platform();
        let _ = self.sources.get_bytes(format!("bytes:{path}"));
        let _ = self.get(format!("realpath:{path}"));
        match self.get(format!("stat:{path}")).as_deref() {
            Some("directory") => FileKind::Directory,
            Some("other") => FileKind::Other,
            Some(_) => FileKind::File,
            None => FileKind::Absent,
        }
    }

    fn real_path(&self, path: &Path) -> Option<PathBuf> {
        if self.is_library {
            return Some(path.to_path_buf());
        }
        self.get(format!("realpath:{}", path.display()))
            .map(PathBuf::from)
    }

    fn current_dir(&self) -> PathBuf {
        if self.is_library {
            return PathBuf::new();
        }
        self.get("cwd".into())
            .map(PathBuf::from)
            .unwrap_or_default()
    }

    fn temp_dir(&self) -> PathBuf {
        self.get("tmpdir".into())
            .map(PathBuf::from)
            .unwrap_or_default()
    }

    fn read_text(&self, path: &Path) -> Option<String> {
        if self.is_library {
            return self.get(format!("text:{}", path.display()));
        }
        self.read_bytes(path).map(tla_next_check::decode_text)
    }

    fn read_bytes(&self, path: &Path) -> Option<Vec<u8>> {
        self.sources.get_bytes(format!("bytes:{}", path.display()))
    }

    fn glob_entry_exists(&self, path: &Path) -> Option<bool> {
        if self.is_library {
            return None;
        }
        match self
            .get(format!("class-origin:{}", path.display()))
            .as_deref()
        {
            Some("present") => Some(true),
            Some("absent") => Some(false),
            _ => None,
        }
    }

    fn list_directory(&self, path: &Path) -> Option<Vec<Entry>> {
        parse_entries(&self.get(format!("entries:{}", path.display()))?)
    }

    fn apply(&self, operation: &FileOperation) -> bool {
        self.files.borrow_mut().push(operation.clone());
        true
    }

    fn load_module(&self, directories: &[&Path], name: &str) -> Result<Option<String>, PathBuf> {
        if self.is_library {
            // The library always supplies the engine's own copy of these modules.
            if REPLACEABLE_TLC_MODULES.contains(&name) {
                return Ok(None);
            }
            return Ok(self.get(format!("module:{name}")));
        }
        resolve::load_module(self, directories, name)
    }

    fn load_class(&self, directories: &[&Path], name: &str) -> Option<(PathBuf, Vec<u8>)> {
        if self.is_library {
            if self.class_origin(directories, name) == tla_front::model::ClassOrigin::Absent {
                return None;
            }
            let bytes = self.sources.get_bytes(format!("class:{name}"))?;
            return Some((PathBuf::from(format!("{name}.class")), bytes));
        }
        if self.class_origin(directories, name) == tla_front::model::ClassOrigin::Absent {
            return None;
        }
        resolve::load_class(self, directories, name)
    }

    fn class_origin(&self, directories: &[&Path], name: &str) -> tla_front::model::ClassOrigin {
        use tla_front::model::ClassOrigin;
        if self.is_library {
            return match self.get("class-space".to_owned()).as_deref() {
                Some("absent") => ClassOrigin::Absent,
                _ => ClassOrigin::Unknown,
            };
        }
        let mut found = ClassOrigin::Absent;
        for directory in directories {
            let path = self
                .platform()
                .join(&directory.to_string_lossy(), &format!("{name}.class"));
            match self.get(format!("class-origin:{path}")).as_deref() {
                Some("present") => return ClassOrigin::Present,
                Some("absent") => {}
                _ => found = ClassOrigin::Unknown,
            }
        }
        found
    }

    fn get_file_describer<'h>(&'h self, files: &Files) -> FileDescription<'h> {
        if self.is_library {
            return Box::new(|_, _| Ok(String::new()));
        }
        let describer = FileDescriber::new(files, self);
        Box::new(move |name, origin| describer.describe(name, origin))
    }

    fn get_variable(&self, name: &str) -> Option<String> {
        let passed = self
            .variables
            .iter()
            .find(|(variable, _)| variable == name)
            .map(|(_, value)| value.clone());
        if passed.is_some()
            || self.is_library
            || !(tla_next_check::JVM_VARIABLES.contains(&name)
                || matches!(name, "PATH" | "TLAPM_CACHE_DIR"))
        {
            return passed;
        }
        self.get(format!("variable:{name}"))
    }

    fn now(&self) -> SystemTime {
        self.now + self.started.elapsed()
    }

    fn zone(&self) -> &Zone {
        &self.zone
    }

    fn zone_id(&self) -> Option<String> {
        if self.is_library {
            return self.zone.is_utc().then(|| "UTC".to_owned());
        }
        if !cfg!(unix) && self.platform() == Platform::Unix {
            return self.get_answered_zone_id();
        }
        let variable = self.sources.get_answered("variable:TZ");
        let link = self.sources.get_answered(ZONE_PATH);
        tla_next_check::zone::get_id(variable, link, &self.zone)
    }

    fn machine(&self) -> &Machine {
        &self.machine
    }

    fn is_file_system(&self) -> bool {
        !self.is_library
    }

    fn read_spec_file(&self, path: &str) -> Option<Vec<u8>> {
        self.get(format!("read:{path}")).map(String::into_bytes)
    }

    fn spec_files_read(&self) -> Vec<(String, Option<Vec<u8>>)> {
        self.sources
            .get_answered_with("read:")
            .into_iter()
            .map(|(key, text)| {
                (
                    key["read:".len()..].to_owned(),
                    text.map(String::into_bytes),
                )
            })
            .collect()
    }

    fn write_file(&self, path: &Path, bytes: &[u8], is_appended: bool) -> bool {
        let is_written = self.is_library || self.is_writable(path);
        if is_written {
            self.writes.borrow_mut().push((
                path.display().to_string(),
                bytes.to_vec(),
                is_appended,
            ));
        }
        is_written
    }

    // Pending writes are handed to JavaScript only after the check succeeds.
    fn keep_file(&self, _path: &Path) -> bool {
        true
    }

    fn prepare_write(&self, path: &Path) {
        if !self.is_library {
            self.is_writable(path);
        }
    }

    fn can_write(&self, path: &Path) -> bool {
        if self.is_library {
            return is_directory_there(self, path);
        }
        self.is_writable(path)
    }

    fn is_plain(&self) -> bool {
        self.is_library
    }

    fn is_complete(&self) -> bool {
        !self.sources.has_needed()
    }

    fn is_checking_several(&self) -> bool {
        false
    }
}

fn get_number(value: &HostValue, what: &str) -> Result<f64, String> {
    match value {
        HostValue::Number(number) => Ok(*number),
        _ => Err(format!("{what} must be a number")),
    }
}

/// `checkSources(args, known, machine)`, on a persistent thread with a deep stack (inline on wasm).
pub fn check_sources(arguments: &[HostValue]) -> HookResult {
    let (args, host) = parse_check_input(arguments)?;
    tla_next_check::on_search_stack(move || check(args, host))
}

fn parse_check_input(arguments: &[HostValue]) -> Result<(Vec<String>, SourcesHost), String> {
    let [args, known, machine] = arguments else {
        return Err("checkSources takes the arguments, what is known and the machine".into());
    };
    let args = get_strings(args, "the arguments")?;
    let HostValue::Array(machine) = machine else {
        return Err("the machine must be an array".into());
    };
    let [
        system,
        release,
        arch,
        cores,
        memory,
        pid,
        now,
        zone,
        variables,
        is_library,
    ] = machine.as_slice()
    else {
        return Err("the machine must be [system, release, arch, cores, memoryMegabytes, pid, now, zone, variables, isLibrary]".into());
    };
    let HostValue::Bool(is_library) = *is_library else {
        return Err("isLibrary must be a boolean".into());
    };
    let HostValue::Array(variables) = variables else {
        return Err("the variables must be an array of [name, value] pairs".into());
    };
    let variables = variables
        .iter()
        .map(|pair| match get_strings(pair, "a variable")?.as_slice() {
            [name, value] => Ok((name.clone(), value.clone())),
            _ => Err("a variable must be a [name, value] pair".to_owned()),
        })
        .collect::<Result<_, String>>()?;
    let host = SourcesHost {
        sources: Sources::new(known)?,
        machine: Machine {
            system: get_text(system, "the system")?,
            release: get_text(release, "the release")?,
            arch: get_text(arch, "the architecture")?,
            cores: get_number(cores, "the cores")?.max(1.0) as usize,
            memory_megabytes: get_number(memory, "the memory")? as u64,
            pid: get_number(pid, "the pid")? as u32,
        },
        now: UNIX_EPOCH + Duration::from_millis(get_number(now, "now")? as u64),
        started: Instant::now(),
        zone: match &*get_text(zone, "the zone")? {
            "" => Zone::local(),
            rule => parse_rule(rule).map_or(Zone::UTC, Zone::from_rule),
        },
        variables,
        is_library,
        writes: RefCell::default(),
        files: RefCell::default(),
    };
    Ok((args, host))
}

fn check(args: Vec<String>, host: SourcesHost) -> HookResult {
    let _tokens = tla_front::lexer::SharedTokens::start();
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let mut output = Output {
        out: &mut out,
        err: &mut err,
        host: &host,
        outcome: Outcome::default(),
    };
    let exit_code = tla_next_check::run(&args, &mut output);
    let outcome = output.outcome;
    if let Some(needed) = host.sources.get_needed() {
        return Ok(needed);
    }
    let err = String::from_utf8_lossy(&err);
    let declined = match &outcome.thrown {
        Some(Thrown::NotNative(reason)) if outcome.status.is_none() => Some(*reason),
        _ => err
            .lines()
            .find_map(|line| line.strip_prefix(NOT_NATIVE))
            .filter(|_| exit_code == 1),
    };
    if let Some(reason) = declined {
        let wasm_stack = reason
            .rsplit_once(": ")
            .is_some_and(|(_, detail)| detail == tla_engine::machine::WEBASSEMBLY_TOO_DEEP);
        return Ok(HostValue::Object(vec![
            ("kind", HostValue::text("declined")),
            ("reason", HostValue::text(reason)),
            ("wasmStack", HostValue::Bool(wasm_stack)),
        ]));
    }
    Ok(HostValue::Object(vec![
        ("kind", HostValue::text("checked")),
        ("exitCode", HostValue::Number(f64::from(exit_code))),
        ("out", HostValue::text(&String::from_utf8_lossy(&out))),
        ("err", HostValue::text(&err)),
        ("thrown", get_thrown(&outcome)),
        ("outcome", get_outcome(outcome)),
        (
            "writes",
            HostValue::Array(
                host.writes
                    .take()
                    .into_iter()
                    .map(|(path, bytes, is_appended)| {
                        HostValue::Object(vec![
                            ("path", HostValue::text(&path)),
                            ("bytes", HostValue::Uint8s(bytes)),
                            ("isAppended", HostValue::Bool(is_appended)),
                        ])
                    })
                    .collect(),
            ),
        ),
        ("files", get_journal(&host.files.borrow())),
    ]))
}

fn get_thrown(outcome: &Outcome) -> HostValue {
    let (Some(thrown), None) = (&outcome.thrown, outcome.status) else {
        return HostValue::Undefined;
    };
    let prints = (
        "prints",
        HostValue::Array(
            outcome
                .prints
                .iter()
                .map(|text| HostValue::text(text))
                .collect(),
        ),
    );
    let get_errors = |errors: &[SanyError]| {
        HostValue::Array(
            errors
                .iter()
                .map(|error| {
                    HostValue::Object(vec![
                        ("location", HostValue::text(&error.location)),
                        ("message", HostValue::text(&error.message)),
                    ])
                })
                .collect(),
        )
    };
    match thrown {
        Thrown::Syntax(report) => HostValue::Object(vec![
            ("kind", HostValue::text("syntax")),
            (
                "sany",
                HostValue::Object(vec![
                    ("errors", get_errors(&report.errors)),
                    ("warnings", get_errors(&report.warnings)),
                    ("isFatal", HostValue::Bool(report.is_fatal)),
                    (
                        "parseError",
                        report
                            .parse_error
                            .as_ref()
                            .map_or(HostValue::Undefined, |text| HostValue::text(text)),
                    ),
                ]),
            ),
            prints,
        ]),
        Thrown::Config(message) => HostValue::Object(vec![
            ("kind", HostValue::text("config")),
            ("message", HostValue::text(message)),
            prints,
        ]),
        Thrown::Evaluation(message) => HostValue::Object(vec![
            ("kind", HostValue::text("evaluation")),
            ("message", HostValue::text(message)),
            prints,
        ]),
        Thrown::StackOverflow => {
            HostValue::Object(vec![("kind", HostValue::text("stack-overflow")), prints])
        }
        Thrown::NotNative(_) => HostValue::Undefined,
    }
}

fn get_outcome(outcome: Outcome) -> HostValue {
    let Some(status) = outcome.status else {
        return HostValue::Undefined;
    };
    let counts = outcome.counts;
    let progress = progress::progress(&outcome);
    let violations = outcome.violations.into_iter().map(|reported| {
        let states = reported.states.into_iter().map(|state| {
            let variables = state.variables.into_iter().map(|variable| {
                HostValue::Array(vec![
                    HostValue::text(&variable.name),
                    HostValue::text(&variable.text),
                    HostValue::text(&variable.data),
                ])
            });
            HostValue::Object(vec![
                ("label", HostValue::text(&state.label)),
                ("variables", HostValue::Array(variables.collect())),
            ])
        });
        HostValue::Object(vec![
            ("code", HostValue::Number(f64::from(reported.code))),
            ("headline", HostValue::text(&reported.headline)),
            ("states", HostValue::Array(states.collect())),
            (
                "loopStart",
                reported.loop_start.map_or(HostValue::Undefined, |start| {
                    HostValue::Number(start as f64)
                }),
            ),
        ])
    });
    HostValue::Object(vec![
        ("status", HostValue::text(status)),
        (
            "generatedStates",
            HostValue::Number(counts.generated as f64),
        ),
        ("distinctStates", HostValue::Number(counts.distinct as f64)),
        ("queuedStates", HostValue::Number(counts.queued as f64)),
        ("depth", HostValue::Number(counts.depth as f64)),
        (
            "prints",
            HostValue::Array(
                outcome
                    .prints
                    .iter()
                    .map(|text| HostValue::text(text))
                    .collect(),
            ),
        ),
        (
            "sanyWarnings",
            HostValue::Array(
                outcome
                    .sany_warnings
                    .iter()
                    .map(|text| HostValue::text(text))
                    .collect(),
            ),
        ),
        ("violations", HostValue::Array(violations.collect())),
        ("progress", progress),
    ])
}

/// `resolveFiles(args, given, request, known)`: one of `{ kind: "needed", keys }`,
/// `{ kind: "declined", reason }`, or for the request (`resolve_files`):
///
/// - `spec`: `{ kind: "spec", path, name, directories, config, missingConfig, unreadable, missing }`,
///   with the configuration's path or the name TLC says it doesn't find, a file TLC finds but can't
///   read, and what TLC prints where it doesn't find the spec;
/// - `module:<name>`: `{ kind: "module", text }`, or `{ kind: "unreadable", path }`;
/// - `class:<name>`: `{ kind: "class", path, bytes }`;
/// - `file:<origin>:<name>` and `missing:<file name>`: `{ kind: "text", text }`.
pub fn resolve_files(arguments: &[HostValue]) -> HookResult {
    let [args, given, request, known] = arguments else {
        return Err(
            "resolveFiles takes the arguments, the spec, the request and what is known".into(),
        );
    };
    let args = get_strings(args, "the arguments")?;
    let host = SourcesHost {
        sources: Sources::new(known)?,
        machine: Machine {
            system: String::new(),
            release: String::new(),
            arch: String::new(),
            cores: 1,
            memory_megabytes: 0,
            pid: 0,
        },
        now: UNIX_EPOCH,
        started: Instant::now(),
        zone: Zone::UTC,
        variables: Vec::new(),
        is_library: false,
        writes: RefCell::default(),
        files: RefCell::default(),
    };
    let resolved = resolve::resolve_files(
        &args,
        &get_text(given, "the spec")?,
        &get_text(request, "the request")?,
        &host,
    );
    if let Some(needed) = host.sources.get_needed() {
        return Ok(needed);
    }
    let path = |path: &Path| HostValue::text(&path.to_string_lossy());
    let optional =
        |text: Option<String>| text.map_or(HostValue::Undefined, |text| HostValue::text(&text));
    Ok(HostValue::Object(match resolved {
        Resolved::Spec {
            path: spec,
            name,
            directories,
            config,
            unreadable,
            missing,
        } => {
            let (config, missing_config) = match config {
                Config::Found(found) => (path(&found), HostValue::Undefined),
                Config::Missing(name) => (HostValue::Undefined, HostValue::text(&name)),
                Config::NotNative(reason) => {
                    return Ok(HostValue::Object(vec![
                        ("kind", HostValue::text("declined")),
                        ("reason", HostValue::text(reason)),
                    ]));
                }
            };
            vec![
                ("kind", HostValue::text("spec")),
                ("path", HostValue::text(&spec)),
                ("name", HostValue::text(&name)),
                (
                    "directories",
                    HostValue::Array(
                        directories
                            .iter()
                            .map(|directory| HostValue::text(directory))
                            .collect(),
                    ),
                ),
                ("config", config),
                ("missingConfig", missing_config),
                (
                    "unreadable",
                    unreadable.map_or(HostValue::Undefined, |found| path(&found)),
                ),
                ("missing", optional(missing)),
            ]
        }
        Resolved::Module(Ok(text)) => vec![
            ("kind", HostValue::text("module")),
            ("text", optional(text)),
        ],
        Resolved::Module(Err(found)) => vec![
            ("kind", HostValue::text("unreadable")),
            ("path", path(&found)),
        ],
        Resolved::Class(class) => {
            let (found, bytes) = class.map_or(
                (HostValue::Undefined, HostValue::Undefined),
                |(found, bytes)| (path(&found), HostValue::Uint8s(bytes)),
            );
            vec![
                ("kind", HostValue::text("class")),
                ("path", found),
                ("bytes", bytes),
            ]
        }
        Resolved::Text(text) => vec![
            ("kind", HostValue::text("text")),
            ("text", HostValue::text(&text)),
        ],
        Resolved::NotNative(reason) => vec![
            ("kind", HostValue::text("declined")),
            ("reason", HostValue::text(&reason)),
        ],
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_clock_goes_on_from_the_time_given() {
        let host = SourcesHost {
            sources: Sources::new(&HostValue::Array(Vec::new())).expect("no sources"),
            machine: Machine {
                system: String::new(),
                release: String::new(),
                arch: String::new(),
                cores: 1,
                memory_megabytes: 1,
                pid: 1,
            },
            now: UNIX_EPOCH,
            started: Instant::now(),
            zone: Zone::UTC,
            variables: Vec::new(),
            is_library: false,
            writes: RefCell::default(),
            files: RefCell::default(),
        };
        let first = host.now();
        std::thread::sleep(Duration::from_millis(5));
        assert!(host.now() > first && first >= UNIX_EPOCH);
    }
    #[test]
    fn parent_runtime_is_modeled_but_for_a_java_launch_on_the_cli() {
        use tla_front::model::ParentRuntime;
        for is_library in [false, true] {
            let host = host(&[], Vec::new(), is_library);
            for java_launch in [false, true] {
                assert_eq!(
                    host.modeled_parent_runtime(java_launch),
                    if java_launch && !is_library {
                        ParentRuntime::Unknown
                    } else {
                        ParentRuntime::ModeledTlcMasterJdk21
                    }
                );
            }
        }
    }

    #[test]
    fn the_cli_knows_the_zone_it_was_told_and_asks_for_none() {
        let localtime = (
            "realpath:/etc/localtime",
            "/usr/share/zoneinfo/America/New_York",
        );
        for (known, is_library, id) in [
            (&[localtime][..], false, Some("America/New_York")),
            (&[localtime, ("variable:TZ", "GMT")], false, Some("GMT")),
            (&[localtime], true, Some("UTC")),
        ] {
            let host = host(known, Vec::new(), is_library);
            assert_eq!(host.zone_id().as_deref(), id);
            assert!(!host.sources.has_needed());
        }
    }

    #[test]
    fn webassembly_knows_a_copy_of_utcs_file_from_what_it_was_told() {
        let bytes = |key: &str, bytes: &[u8]| {
            HostValue::Array(vec![
                HostValue::text(key),
                HostValue::Uint8s(bytes.to_vec()),
            ])
        };
        for (local, id) in [(b"utc", Some("UTC")), (b"gmt", Some("GMT")), (b"wet", None)] {
            let mut host = host(&[], Vec::new(), false);
            host.sources = Sources::new(&HostValue::Array(vec![
                HostValue::Array(vec![
                    HostValue::text(ZONE_PATH),
                    HostValue::text("/etc/localtime"),
                ]),
                bytes("bytes:/etc/localtime", local),
                bytes("bytes:/usr/share/zoneinfo/UTC", b"utc"),
                bytes("bytes:/usr/share/zoneinfo/GMT", b"gmt"),
            ]))
            .expect("the sources");
            assert_eq!(host.get_answered_zone_id().as_deref(), id);
        }
        let mut host = host(&[], Vec::new(), false);
        host.sources = Sources::new(&HostValue::Array(vec![HostValue::Array(vec![
            HostValue::text(ZONE_PATH),
            HostValue::Undefined,
        ])]))
        .expect("the sources");
        assert_eq!(host.get_answered_zone_id().as_deref(), Some("GMT"));
    }

    #[test]
    fn the_cli_reads_the_jvm_variables_as_keys() {
        let passed = vec![("TLA_NEXT_X".to_owned(), "1".to_owned())];
        let cli = host(&[], passed.clone(), false);
        assert_eq!(cli.get_variable("TLA_NEXT_X").as_deref(), Some("1"));
        assert_eq!(cli.get_variable("TZ"), None);
        assert!(!cli.sources.has_needed());
        assert_eq!(cli.get_variable("CLASSPATH"), None);
        assert!(cli.sources.has_needed());
        let cli = host(
            &[
                ("variable:CLASSPATH", "/lib"),
                ("variable:JAVA_TOOL_OPTIONS", "-Dx=1"),
            ],
            passed.clone(),
            false,
        );
        assert_eq!(cli.get_variable("CLASSPATH").as_deref(), Some("/lib"));
        assert_eq!(
            cli.get_variable("JAVA_TOOL_OPTIONS").as_deref(),
            Some("-Dx=1")
        );
        let library = host(&[], passed, true);
        assert_eq!(library.get_variable("CLASSPATH"), None);
        assert!(!library.sources.has_needed());
    }

    fn host(
        answers: &[(&str, &str)],
        variables: Vec<(String, String)>,
        is_library: bool,
    ) -> SourcesHost {
        let values = answers
            .iter()
            .map(|(key, value)| {
                HostValue::Array(vec![HostValue::text(key), HostValue::text(value)])
            })
            .collect();
        SourcesHost {
            sources: Sources::new(&HostValue::Array(values)).unwrap(),
            machine: Machine {
                system: String::new(),
                release: String::new(),
                arch: String::new(),
                cores: 1,
                memory_megabytes: 1,
                pid: 1,
            },
            now: UNIX_EPOCH,
            started: Instant::now(),
            zone: Zone::UTC,
            variables,
            is_library,
            writes: RefCell::default(),
            files: RefCell::default(),
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn persistent_check_thread_reuses_worker_and_recovers_from_panics() {
        let get_id = || {
            tla_next_check::on_search_stack(|| {
                Ok::<_, String>(HostValue::text(&format!(
                    "{:?}",
                    std::thread::current().id()
                )))
            })
            .unwrap()
        };
        let first = get_id();
        let second = get_id();
        assert_eq!(first, second);

        let panicked = std::panic::catch_unwind(|| {
            let _: HookResult = tla_next_check::on_search_stack(|| panic!("boom"));
        });
        assert!(panicked.is_err());

        let recovered = get_id();
        assert_ne!(recovered, first);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn persistent_check_thread_handles_concurrent_callers() {
        let handles: Vec<_> = (0..4)
            .map(|i| {
                std::thread::spawn(move || {
                    let result = tla_next_check::on_search_stack(move || {
                        Ok::<_, String>(HostValue::Number(i as f64))
                    })
                    .unwrap();
                    assert_eq!(result, HostValue::Number(i as f64));
                })
            })
            .collect();
        for handle in handles {
            handle.join().unwrap();
        }
    }
}
