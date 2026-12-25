mod config;
mod fingerprints;

use fingerprints::{erase_fingerprints, print_fingerprints};
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::mpsc::channel;
use std::time::Duration;

use prove_obligations::bytes;
use prove_obligations::errors::{ObligationError, quote_ocaml};
use prove_obligations::expression::{
    Channel, ObligationWarning, get_at_prefix, get_locus_prefix, get_locus_text,
};
use prove_obligations::format::{format, render_doc};
use prove_obligations::generate::LineRange;
use prove_obligations::index::{
    MissingModules, ModuleObligations, ObligationSource, PrintedObligation, WHOLE_MODULE,
    format_summary, load_obligations,
};
use prove_obligations::prep::fingerprint::get_fingerprint;
use prove_obligations::prep::methods::{Method, is_frontend, obligation_methods};
use prove_obligations::prep::normalize::{
    expand_defs, normalize_expand, normalize_sequent, reveal_trivial_fact,
};
use prove_obligations::printer::{format_obligation, print_sequent};
use prove_obligations::proof::ObligationKind;
use prove_obligations::ship::{DEFAULT_SMT_LOGIC, ProofAttempt, encode_proof_theory, is_smt_lib};
use prove_obligations::tlaps_module::TLAPS_MODULE;
use tla_engine::clock::Instant;
use tla_next_prover::driver::{
    Answer, Attempt, COOPER_WARNING, Cache, Prover, Report, Settings, Status, Step, Task,
};
use tla_next_prover::tlapm_cache::{FingerprintTable, KnownResults, LocalTime, load_fingerprints};
use tla_next_prover::{Cancel, DecideError, Limits, Statistic, Verdict};

use crate::check::not_native;
use crate::host::{Entry, FileKind, Host};
use crate::host_path::Platform;
use crate::messages::Output;
use crate::outcome::Outcome;
use crate::overlay::Overlay;
use crate::time::civil_from_days;

const TLAPM_VERSION: &str = "9ed0376";

mod args;
mod recheck;
use args::Parsed;

// Schedule.run's bounds on --threads.
const MAXIMUM_THREADS: usize = 99;

const STRICT_FAILED: i32 = 10;
const STRICT_INCOMPLETE: i32 = 11;
const STRICT_EMPTY_TARGET: i32 = 12;

const FAILURE_STATUS: i32 = 3;

const UNPROVED_ENDING: &str = concat!(
    " tlapm ending abnormally with Failure(\"backend errors: there are unproved obligations\")\n",
    "Raised at Stdlib.failwith in file \"stdlib.ml\", line 29, characters 17-33\n",
);

const MODULE_BACKTRACE: &str = concat!(
    "Called from Tlapm_lib.process_module in file \"src/tlapm_lib.ml\", lines 492-493, characters 12-37\n",
    "Called from Tlapm_lib.main.f in file \"src/tlapm_lib.ml\", line 640, characters 23-43\n",
    "Called from Stdlib__List.fold_left in file \"list.ml\", line 125, characters 24-34\n",
    "Called from Tlapm_lib.main in file \"src/tlapm_lib.ml\", line 643, characters 13-40\n",
    "Called from Tlapm_lib.init in file \"src/tlapm_lib.ml\", line 659, characters 8-59\n",
);

// Fpfile.fp_init keeps this many runs of history.
const HISTORY_SIZE: usize = 10;

#[cfg(not(target_arch = "wasm32"))]
const PROVE_STACK_BYTES: usize = 256 * 1024 * 1024;

const PACKAGE: &str = include_str!("../../../js/package.json");

fn get_stored_version() -> String {
    let version = PACKAGE
        .split_once("\"version\": \"")
        .and_then(|(_, rest)| rest.split_once('"'))
        .map_or("", |(version, _)| version);
    format!("tla-ts {version}")
}

struct Decline(String);

type Run<T> = Result<T, Decline>;

fn decline<T>(reason: impl Into<String>) -> Run<T> {
    Err(Decline(reason.into()))
}

type Call<'a> = Box<dyn FnOnce(&mut Session<'_>) + Send + 'a>;

struct Session<'o> {
    output: Output<'o>,
    overlay: Overlay,
}

impl Session<'_> {
    fn host(&self) -> &dyn Host {
        self.output.host
    }

    fn get_kind(&self, path: &Path) -> FileKind {
        self.overlay.get_kind(path, self.output.host)
    }

    fn read(&self, path: &Path) -> Option<Vec<u8>> {
        self.overlay.read(path, self.output.host)
    }
}

struct Io<'a> {
    send: Box<dyn Fn(Call<'a>) + 'a>,
}

impl<'a> Io<'a> {
    fn call<R: Send + 'a>(&self, work: impl FnOnce(&mut Session<'_>) -> R + Send + 'a) -> R {
        let (answer, answered) = channel();
        (self.send)(Box::new(move |session| {
            let _ = answer.send(work(session));
        }));
        answered.recv().expect("the output's thread answers")
    }

    fn out(&self, text: String) {
        self.call(move |session| {
            let _ = session.output.out.write_all(text.as_bytes());
        });
    }

    fn err(&self, text: String) {
        self.call(move |session| {
            let _ = session.output.err.write_all(text.as_bytes());
        });
    }

    fn get_kind(&self, path: &str) -> FileKind {
        let path = PathBuf::from(path);
        self.call(move |session| session.get_kind(&path))
    }

    fn exists(&self, path: &str) -> bool {
        self.get_kind(path) != FileKind::Absent
    }

    fn platform(&self) -> Platform {
        self.call(|session| session.output.host.platform())
    }
}

#[derive(Default)]
struct Recording {
    chunks: RefCell<Vec<(bool, Vec<u8>)>>,
}

struct Recorder<'r> {
    recording: &'r Recording,
    is_err: bool,
}

impl Write for Recorder<'_> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let mut chunks = self.recording.chunks.borrow_mut();
        match chunks.last_mut() {
            Some((is_err, chunk)) if *is_err == self.is_err => chunk.extend_from_slice(bytes),
            _ => chunks.push((self.is_err, bytes.to_vec())),
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

pub fn run(args: &[String], output: &mut Output<'_>) -> i32 {
    let recording = Recording::default();
    let (result, overlay) = {
        let mut out = Recorder {
            recording: &recording,
            is_err: false,
        };
        let mut err = Recorder {
            recording: &recording,
            is_err: true,
        };
        let mut session = Session {
            output: Output {
                out: &mut out,
                err: &mut err,
                host: output.host,
                outcome: Outcome::default(),
            },
            overlay: Overlay::default(),
        };
        let result = run_in_place(args, &mut session);
        (result, session.overlay)
    };
    let status = match result {
        Ok(status) => status,
        Err(Decline(reason)) => return not_native(output, &reason),
    };
    for operation in overlay.into_journal() {
        if !output.host.apply_staged(&operation) {
            return not_native(output, &operation.get_failure());
        }
    }
    for (is_err, chunk) in recording.chunks.into_inner() {
        let _ = if is_err {
            output.err.write_all(&chunk)
        } else {
            output.out.write_all(&chunk)
        };
    }
    status
}

#[cfg(target_arch = "wasm32")]
fn run_in_place(args: &[String], session: &mut Session<'_>) -> Run<i32> {
    let session = RefCell::new(session);
    let io = Io {
        send: Box::new(|call: Call<'_>| call(&mut session.borrow_mut())),
    };
    run_tlapm(&io, args)
}

#[cfg(not(target_arch = "wasm32"))]
fn run_in_place(args: &[String], session: &mut Session<'_>) -> Run<i32> {
    std::thread::scope(|scope| {
        let (calls, received) = channel::<Call<'_>>();
        let running = std::thread::Builder::new()
            .name("tla-next tlapm".into())
            .stack_size(PROVE_STACK_BYTES)
            .spawn_scoped(scope, move || {
                let io = Io {
                    send: Box::new(move |call| calls.send(call).expect("the output's thread")),
                };
                run_tlapm(&io, args)
            });
        let Ok(running) = running else {
            return decline("a thread for tlapm's run, which the system refuses");
        };
        for call in received {
            call(session);
        }
        running
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

// OCaml's max_int, the largest of its 63-bit integers.
const OCAML_MAX_INT: i64 = (1 << 62) - 1;

/// OCaml's `int_of_string` (`parse_intnat` in runtime/ints.c): a sign, a prefix `0x`, `0o`, `0b` or
/// `0u`, and digits, with `_` after the first; a decimal must fit in 63 bits, and a prefixed one in
/// 63 bits unsigned, which wraps.
fn parse_int(text: &str) -> Option<i64> {
    let bytes = text.as_bytes();
    let (is_negative, mut rest) = match bytes.first() {
        Some(b'-') => (true, &bytes[1..]),
        Some(b'+') => (false, &bytes[1..]),
        _ => (false, bytes),
    };
    let (base, is_signed) = match rest {
        [b'0', b'x' | b'X', ..] => (16, false),
        [b'0', b'o' | b'O', ..] => (8, false),
        [b'0', b'b' | b'B', ..] => (2, false),
        [b'0', b'u' | b'U', ..] => (10, false),
        _ => (10, true),
    };
    if !is_signed {
        rest = &rest[2..];
    }
    let digit = |byte: u8| char::from(byte).to_digit(16).filter(|digit| *digit < base);
    let (first, rest) = rest.split_first()?;
    let mut value = u64::from(digit(*first)?);
    for byte in rest {
        if *byte == b'_' {
            continue;
        }
        let digit = digit(*byte)?;
        value = value
            .checked_mul(u64::from(base))?
            .checked_add(u64::from(digit))?;
    }
    let limit = 1_u64 << 62;
    if is_signed {
        if value > limit || (value == limit && !is_negative) {
            return None;
        }
    } else if value >= limit << 1 {
        return None;
    }
    let value = if is_negative {
        value.wrapping_neg()
    } else {
        value
    };
    // Val_long keeps the low 63 bits.
    Some(((value << 1) as i64) >> 1)
}

/// OCaml's `+` on its 63-bit integers, which wraps.
fn add_ocaml(left: i64, right: i64) -> i64 {
    (left.wrapping_add(right) << 1) >> 1
}

/// Tlapm_args.quote_if_needed.
fn quote_shell_argument(arg: &str) -> String {
    let is_plain = !arg.is_empty()
        && arg
            .chars()
            .all(|character| character.is_ascii_alphanumeric() || "+,-./:=@_".contains(character));
    if is_plain {
        arg.to_owned()
    } else {
        format!("'{}'", arg.replace('\'', "'\\''"))
    }
}

/// C's `%g`: six significant digits, without trailing zeros, in exponent form outside 1e-4 to 1e6.
fn format_general(value: f64) -> String {
    if value.is_nan() {
        return "nan".to_owned();
    }
    if value.is_infinite() {
        return if value > 0.0 { "inf" } else { "-inf" }.to_owned();
    }
    if value == 0.0 {
        return if value.is_sign_negative() { "-0" } else { "0" }.to_owned();
    }
    let scientific = format!("{value:.5e}");
    let (mantissa, exponent) = scientific.split_once('e').expect("an exponent");
    let exponent: i32 = exponent.parse().expect("an exponent");
    let trim = |text: &str| {
        if text.contains('.') {
            text.trim_end_matches('0').trim_end_matches('.').to_owned()
        } else {
            text.to_owned()
        }
    };
    if !(-4..6).contains(&exponent) {
        let sign = if exponent < 0 { '-' } else { '+' };
        return format!("{}e{sign}{:02}", trim(mantissa), exponent.abs());
    }
    let decimals = usize::try_from(5 - exponent).unwrap_or(0);
    trim(&format!("{value:.decimals$}"))
}

fn get_dirname(path: &str) -> String {
    let bytes = path.as_bytes();
    if bytes.is_empty() {
        return ".".to_owned();
    }
    let has_root = bytes[0] == b'/';
    let mut end = None;
    let mut is_slash_matched = true;
    for index in (1..bytes.len()).rev() {
        if bytes[index] == b'/' {
            if !is_slash_matched {
                end = Some(index);
                break;
            }
        } else {
            is_slash_matched = false;
        }
    }
    match end {
        None if has_root => "/".to_owned(),
        None => ".".to_owned(),
        Some(1) if has_root => "//".to_owned(),
        Some(end) => path[..end].to_owned(),
    }
}

fn join_paths(left: &str, right: &str) -> String {
    let joined = match (left.is_empty(), right.is_empty()) {
        (true, true) => return ".".to_owned(),
        (true, false) => right.to_owned(),
        (false, true) => left.to_owned(),
        (false, false) => format!("{left}/{right}"),
    };
    let is_absolute = joined.starts_with('/');
    let is_directory = joined.ends_with('/');
    let mut parts: Vec<&str> = Vec::new();
    for part in joined.split('/') {
        match part {
            "" | "." => {}
            ".." if parts.last().is_some_and(|last| *last != "..") => {
                parts.pop();
            }
            ".." if is_absolute => {}
            other => parts.push(other),
        }
    }
    let mut normalized = parts.join("/");
    if normalized.is_empty() && !is_absolute {
        normalized.push('.');
    }
    if is_directory && !normalized.is_empty() {
        normalized.push('/');
    }
    if is_absolute {
        format!("/{normalized}")
    } else {
        normalized
    }
}

/// What a warning prints, by its channel: Util.printf on stdout, Errors.err as a toolbox message
/// or on stderr, and what only the toolbox sees.
fn format_warning(warning: &ObligationWarning, is_toolbox: bool) -> Option<Printed> {
    let text = format!("{}\n", warning.text);
    match warning.channel {
        Channel::Stdout => Some(Printed::Out(text)),
        Channel::Toolbox | Channel::ToolboxOnly if is_toolbox => {
            Some(Printed::Err(format_toolbox_message(&[
                "type:warning".to_owned(),
                format!("msg:{}", warning.text),
            ])))
        }
        Channel::ToolboxOnly => None,
        Channel::Toolbox | Channel::Stderr => Some(Printed::Err(text)),
    }
}

fn format_toolbox_message(fields: &[String]) -> String {
    let mut message = String::from("@!!BEGIN\n");
    for field in fields {
        message.push_str(&format!("@!!{field}\n"));
    }
    message.push_str("@!!END\n\n");
    message
}

fn format_obligation_message(
    obligation: &PrintedObligation,
    status: &str,
    fields: Vec<String>,
) -> String {
    let mut all = vec![
        "type:obligation".to_owned(),
        format!("id:{}", obligation.id),
        format!("loc:{}", obligation.location),
        format!("status:{status}"),
    ];
    all.extend(fields);
    format_toolbox_message(&all)
}

fn get_local_time(host: &dyn Host) -> LocalTime {
    let utc = host
        .now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |duration| duration.as_secs() as i64);
    let seconds = utc + host.zone().offset(utc);
    let (days, second) = (seconds.div_euclid(86_400), seconds.rem_euclid(86_400));
    let (year, month, day) = civil_from_days(days);
    LocalTime {
        year,
        month: month - 1,
        day,
        hours: second / 3600,
        minutes: second / 60 % 60,
        seconds: second % 60,
    }
}

fn get_obligation_error(error: &ObligationError) -> Decline {
    if let ObligationError::Proof { exception, .. } = error {
        let ending = match exception.as_str() {
            "Failure(\"Expr.Levels: ARITY\")" => Some(exception.as_str()),
            prove_obligations::levels::AT_ASSERTION => Some("an assertion failure in Expr.Levels"),
            _ => None,
        };
        if let Some(ending) = ending {
            return Decline(format!(
                "the backtrace tlapm prints as it ends with {ending}"
            ));
        }
    }
    Decline(format!("{}: {}", error.name(), error.message()))
}

fn run_tlapm(io: &Io<'_>, args: &[String]) -> Run<i32> {
    let mut parsed = Parsed::parse(args);
    let is_processing = !parsed.has("-N") && !parsed.has("--summary");
    if let Some(status) = parsed.apply(io)? {
        return Ok(status);
    }
    let files = &parsed.positionals;
    let threads = parsed.get_integers("--threads").map_or_else(
        || io.call(|session| session.host().online_processors()),
        |values| usize::try_from(values[0]).unwrap_or(usize::MAX),
    );
    let module_paths: Vec<String> = files
        .iter()
        .map(|path| {
            if path.ends_with(".tla") {
                path.clone()
            } else {
                format!("{path}.tla")
            }
        })
        .collect();
    let is_toolbox = parsed.has("--toolbox") || parsed.has("--line") || parsed.has("--toolbox-vsn");
    if is_toolbox {
        let command = std::iter::once("tla-next")
            .chain(std::iter::once("tlapm"))
            .chain(args.iter().map(String::as_str))
            .map(quote_shell_argument)
            .collect::<Vec<_>>()
            .join(" ");
        let date = io
            .call(|session| crate::time::format_date(session.host().now(), session.host().zone()));
        io.out(format!(
            "\n\\* TLAPM version {TLAPM_VERSION}\n\\* launched at {date} with command line:\n\\* {command}\n\n"
        ));
    }
    if parsed.has("--stdin") && files.len() != 1 {
        return Ok(args::stdin_usage(io));
    }
    if parsed
        .get("--parser")
        .is_some_and(|values| values[0].eq_ignore_ascii_case("sany"))
        && files.len() != 1
    {
        let error = format!(
            "Failure(\"When using SANY parser backend, exactly one input file must be provided.\")\n{FAILWITH_FRAME}Called from Tlapm_lib.init in file \"src/tlapm_lib.ml\", line 659, characters 8-59\n"
        );
        return args::runtime_failure(io, &parsed, &error);
    }
    parsed.check_run()?;
    // Like tlapm, the last of --toolbox and --line wins, and a 0 means the whole module.
    let mut lines = WHOLE_MODULE;
    for (name, values) in &parsed.options {
        let numbers: Vec<i64> = values
            .iter()
            .map(|value| parse_int(value).unwrap_or_default())
            .collect();
        let get_end = |end: i64| {
            if end == 0 || end == OCAML_MAX_INT {
                f64::INFINITY
            } else {
                end as f64
            }
        };
        match name.as_str() {
            "--toolbox" => {
                lines = LineRange {
                    start: numbers[0] as f64,
                    end: get_end(numbers[1]),
                };
            }
            "--line" if numbers[0] == 0 => lines = WHOLE_MODULE,
            "--line" => {
                lines = LineRange {
                    start: numbers[0] as f64,
                    end: get_end(numbers[0]),
                };
            }
            _ => {}
        }
    }
    let Some(search) = Search::new(io, &parsed, &module_paths)? else {
        return Ok(FAILURE_STATUS);
    };
    tla_next_obligations_reset();
    let generated = generate_obligations(io, &parsed, &module_paths, &search, lines, is_toolbox)?;
    let (modules, module_names) = match generated {
        Generated::Modules(modules, names) => (modules, names),
        Generated::Failed(status) => return Ok(status),
    };
    if parsed.has("--timing") {
        return decline("the tlapm option --timing");
    }
    let status = check_modules(
        io,
        &parsed,
        &modules,
        &module_names,
        CheckOptions {
            lines,
            is_toolbox,
            is_processing,
            print_all: parsed.has("--printallobs"),
            show_fingerprints: parsed.has("--fpp"),
            custom_solver: parsed.has("--solver"),
            spass: std::cell::OnceCell::new(),
            show_provers: parsed
                .get_integers("--toolbox-vsn")
                .is_some_and(|vsn| vsn[0] >= 2),
            threads,
        },
    );
    tla_next_obligations_reset();
    status
}

fn tla_next_obligations_reset() {
    prove_obligations::reset_caches();
}

/// tlapm's standard library: lib/tlapm/stdlib beside bin/tlapm, where it holds TLAPS.tla
/// (`Params.stdlib_path`).
fn find_standard_library(io: &Io<'_>) -> Run<Option<String>> {
    Ok(tlapm_installation(io)?.and_then(|(_, library)| library))
}

fn tlapm_installation(io: &Io<'_>) -> Run<Option<(String, Option<String>)>> {
    let path = io
        .call(|session| session.host().get_variable("PATH"))
        .unwrap_or_default();
    let executable = if io.platform() == Platform::Unix
        && io.call(|session| session.host().has_direct_file_access())
    {
        config::executable_on_path(io, &path, "tlapm")?
    } else {
        path.split(':')
            .map(|directory| join_paths(directory, "tlapm"))
            .find(|file| io.get_kind(file) == FileKind::File)
            .map(PathBuf::from)
    };
    let Some(executable) = executable else {
        return Ok(None);
    };
    let real = io.call(move |session| {
        session
            .host()
            .real_path(&executable)
            .ok_or_else(|| Decline(format!("the real path of {}", executable.display())))
    })?;
    let real = real.to_string_lossy().into_owned();
    let library = join_paths(&get_dirname(&get_dirname(&real)), "lib/tlapm/stdlib");
    let found = io
        .exists(&concat_paths(&library, "TLAPS.tla"))
        .then_some(library);
    Ok(Some((real, found)))
}

fn include_directories(options: &[(String, Vec<String>)], library: Option<&str>) -> Vec<String> {
    let mut includes = Vec::new();
    for (_, values) in options.iter().filter(|(name, _)| name == "-I") {
        let path = &values[0];
        let directory = match (path.strip_prefix('+'), library) {
            (Some(relative), Some(base)) => concat_paths(base, relative),
            _ => path.clone(),
        };
        if library != Some(directory.as_str()) && !includes.contains(&directory) {
            includes.push(directory);
        }
    }
    includes
}

/// Where tlapm looks for a module's file: `M_save.file_search'` in the current directory, each -I
/// directory in the order given and the standard library, and where none has it, `Loader` in the
/// directories of the command line's modules, the current directory, the standard library and
/// each -I directory, the last given first (`Tlapm_lib.setup_loader`).
struct Search {
    directories: Vec<String>,
    loader: Vec<String>,
    archives: Vec<(String, String)>,
}

enum Found {
    File(String),
    Stdin(String),
    Loaded(String, Vec<u8>),
}

impl Search {
    // Params.add_search_dir keeps the standard library first and puts each new directory after it,
    // so that it ends last of all, and the -I directories in the order given.
    fn new(io: &Io<'_>, parsed: &Parsed, files: &[String]) -> Run<Option<Search>> {
        let library = find_standard_library(io)?;
        let includes = include_directories(&parsed.options, library.as_deref());
        let mut directories = vec![".".to_owned()];
        directories.extend(includes.iter().cloned());
        directories.extend(library.iter().cloned());
        let mut loader = vec![".".to_owned()];
        loader.extend(library.iter().cloned());
        loader.extend(includes.iter().rev().cloned());
        for file in files.iter().rev() {
            let directory = get_ocaml_dirname(file);
            if !loader.contains(&directory) {
                loader.insert(0, directory);
            }
        }
        let mut entries = Vec::new();
        for (index, archive) in loader.iter().enumerate().rev() {
            let Some(path) = archive
                .strip_prefix("jar:")
                .or_else(|| archive.strip_prefix("zip:"))
            else {
                continue;
            };
            let (path, prefix) = match path.split_once('!') {
                Some((_, prefix)) if prefix.contains('!') => {
                    let reason = quote_ocaml(&format!("unexpected path format: {path}"));
                    let folds = "Called from Stdlib__List.fold_right in file \"list.ml\", line 130, characters 16-37\n".repeat(index);
                    args::runtime_failure(
                        io,
                        parsed,
                        &format!(
                            "Failure({reason})\n{FAILWITH_FRAME}Called from Tlapm_lib__Loader.make.partition in file \"src/loader.ml\", line 44, characters 17-76\n{folds}Called from Tlapm_lib__Loader.make in file \"src/loader.ml\", line 51, characters 19-59\nCalled from Tlapm_lib__Loader.Global.setup in file \"src/loader.ml\", line 119, characters 19-31\nCalled from Tlapm_lib.main in file \"src/tlapm_lib.ml\", line 618, characters 2-41\nCalled from Tlapm_lib.init in file \"src/tlapm_lib.ml\", line 659, characters 8-59\n"
                        ),
                    )?;
                    return Ok(None);
                }
                Some((path, prefix)) => (
                    path.strip_prefix("file:").unwrap_or(path),
                    prefix.strip_prefix('/').unwrap_or(prefix),
                ),
                None => (path, ""),
            };
            entries.push((path.to_owned(), prefix.to_owned()));
        }
        entries.reverse();
        loader.retain(|path| !path.starts_with("jar:") && !path.starts_with("zip:"));
        Ok(Some(Search {
            directories,
            loader,
            archives: entries,
        }))
    }

    fn find_source(&self, io: &Io<'_>, path: &str) -> Result<Option<Found>, LoadError> {
        let compiled = format!("{}.xtla", path.strip_suffix(".tla").unwrap_or(path));
        let has_compiled = self.find(io, &compiled)?.is_some();
        let source = self.find(io, path)?;
        if source.is_none() && has_compiled {
            return Err(Decline(format!("tlapm's compiled module {compiled}")).into());
        }
        Ok(source)
    }

    fn find(&self, io: &Io<'_>, name: &str) -> Result<Option<Found>, LoadError> {
        let direct = if is_implicit(name) {
            self.directories
                .iter()
                .map(|directory| concat_paths(directory, name))
                .find(|path| io.exists(path))
        } else {
            io.exists(name).then(|| name.to_owned())
        };
        if let Some(file) = direct {
            return Ok(Some(Found::File(file)));
        }
        for directory in &self.loader {
            let path = PathBuf::from(concat_paths(directory, name));
            if let Some(bytes) = io.call(move |session| session.read(&path)) {
                return Ok(Some(Found::Loaded(name.to_owned(), bytes)));
            }
        }
        for (archive, prefix) in &self.archives {
            if io.get_kind(archive) == FileKind::Directory {
                return Err(
                    Decline(format!("a tlapm archive that is a directory: {archive}")).into(),
                );
            }
            let path = PathBuf::from(archive);
            let data = io.call(move |session| {
                session.read(&path).ok_or_else(|| session.host().open_failure(&path, false))
            }).map_err(|reason| match reason {
                Some(reason) => LoadError::Archive {
                    exception: format!(
                        "Sys_error({})\nRaised by primitive operation at Stdlib.open_in_gen in file \"stdlib.ml\", line 405, characters 28-54\nCalled from Stdlib.open_in_bin in file \"stdlib.ml\", line 413, characters 2-47\nCalled from CamlinternalLazy.do_force_block in file \"camlinternalLazy.ml\", line 49, characters 17-27\nRe-raised at",
                        quote_ocaml(&format!("{archive}: {reason}"))
                    ),
                    compiled: name.ends_with(".xtla"),
                },
                None => Decline(format!("a tlapm archive that cannot be read: {archive}")).into(),
            })?;
            let entry = if prefix.is_empty() {
                name.to_owned()
            } else {
                format!("{prefix}/{name}")
            };
            match crate::zip::read_entry(&data, &entry) {
                Ok(Some(bytes)) => return Ok(Some(Found::Loaded(name.to_owned(), bytes))),
                Ok(None) => {}
                Err(error)
                    if error == "no end of central directory record"
                        && !data.windows(4).any(|w| w == b"PK\x05\x06") =>
                {
                    return Err(LoadError::Archive {
                        exception: format!(
                            "Zip.Error({}, \"\", \"end of central directory not found, not a ZIP file\")\nRaised at",
                            quote_ocaml(archive)
                        ),
                        compiled: name.ends_with(".xtla"),
                    });
                }
                Err(error) => return Err(Decline(error).into()),
            }
        }
        Ok(None)
    }
}

/// OCaml's `Filename.is_implicit`.
fn is_implicit(path: &str) -> bool {
    !path.starts_with('/') && !path.starts_with("./") && !path.starts_with("../")
}

/// OCaml's `Filename.concat`.
fn concat_paths(directory: &str, name: &str) -> String {
    if directory.is_empty() || directory.ends_with('/') {
        format!("{directory}{name}")
    } else {
        format!("{directory}/{name}")
    }
}

/// OCaml's `Filename.dirname`.
fn get_ocaml_dirname(path: &str) -> String {
    let bytes = path.as_bytes();
    let Some(mut end) = bytes.len().checked_sub(1) else {
        return ".".to_owned();
    };
    while bytes[end] == b'/' {
        let Some(previous) = end.checked_sub(1) else {
            return "/".to_owned();
        };
        end = previous;
    }
    while bytes[end] != b'/' {
        let Some(previous) = end.checked_sub(1) else {
            return ".".to_owned();
        };
        end = previous;
    }
    while bytes[end] == b'/' {
        let Some(previous) = end.checked_sub(1) else {
            return "/".to_owned();
        };
        end = previous;
    }
    path[..=end].to_owned()
}

enum Generated {
    Modules(Vec<ModuleObligations>, Vec<String>),
    Failed(i32),
}

enum Printed {
    Out(String),
    Err(String),
}

enum LoadError {
    Missing(String),
    CannotOpen(String),
    Archive { exception: String, compiled: bool },
    MissingDependencies(MissingModules),
    Unsupported(Decline),
    Obligation(ObligationError),
}

impl From<MissingModules> for LoadError {
    fn from(error: MissingModules) -> Self {
        Self::MissingDependencies(error)
    }
}

impl From<Decline> for LoadError {
    fn from(error: Decline) -> Self {
        Self::Unsupported(error)
    }
}

impl From<ObligationError> for LoadError {
    fn from(error: ObligationError) -> Self {
        Self::Obligation(error)
    }
}

const FAILWITH_FRAME: &str =
    "Raised at Stdlib.failwith in file \"stdlib.ml\", line 29, characters 17-33\n";
const LOAD_MAIN_FRAMES: &str = concat!(
    "Called from Tlapm_lib__M_save.clocking in file \"src/module/m_save.ml\", line 24, characters 18-22\n",
    "Called from Tlapm_lib.read_new_modules.(fun) in file \"src/tlapm_lib.ml\", line 549, characters 8-57\n",
    "Called from Stdlib__List.fold_left in file \"list.ml\", line 125, characters 24-34\n",
    "Called from Tlapm_lib.main in file \"src/tlapm_lib.ml\", line 627, characters 20-43\n",
    "Called from Tlapm_lib.init in file \"src/tlapm_lib.ml\", line 659, characters 8-59\n",
);

const UNKNOWN_MODULE_FRAMES: &str = concat!(
    "Called from Tlapm_lib__M_save.complete_load.(fun) in file \"src/module/m_save.ml\", line 322, characters 20-56\n",
    "Called from Tlapm_lib__M_save.clocking in file \"src/module/m_save.ml\", line 24, characters 18-22\n",
    "Called from Tlapm_lib.main in file \"src/tlapm_lib.ml\", line 635, characters 14-65\n",
    "Called from Tlapm_lib.init in file \"src/tlapm_lib.ml\", line 659, characters 8-59\n",
);

fn read_main(
    io: &Io<'_>,
    file: &str,
    path: &str,
    search: &Search,
    parsed: &Parsed,
    not_utf8: &NotUtf8,
) -> Result<ObligationSource, LoadError> {
    if io.platform() == Platform::Windows
        && Platform::Windows.is_absolute(path)
        && !path.starts_with('/')
    {
        return Err(Decline(format!(
            "a module named by an absolute Windows path, which tlapm reads only on Unix: {file}"
        ))
        .into());
    }
    let found = if parsed.has("--stdin") {
        Found::Stdin(path.to_owned())
    } else {
        search
            .find_source(io, path)?
            .ok_or_else(|| LoadError::Missing(file.to_owned()))?
    };
    if parsed.has("--verbose") || parsed.has("-v") {
        return Err(Decline("verbose tlapm module processing".into()).into());
    }
    read_module(io, found, Some(path), not_utf8)
}

fn generate_obligations(
    io: &Io<'_>,
    parsed: &Parsed,
    module_paths: &[String],
    search: &Search,
    lines: LineRange,
    is_toolbox: bool,
) -> Run<Generated> {
    let not_utf8 = NotUtf8::default();
    let mains = parsed
        .positionals
        .iter()
        .zip(module_paths)
        .rev()
        .map(|(file, path)| read_main(io, file, path, search, parsed, &not_utf8));
    let mut module_names = Vec::new();
    let generated = load_obligations(
        mains,
        &mut |name| {
            if !module_names.iter().any(|known| known == name) {
                module_names.push(name.to_owned());
            }
            match search.find_source(io, &format!("{name}.tla"))? {
                Some(found) => read_module(io, found, None, &not_utf8).map(Some),
                None => Ok((name == "TLAPS").then(|| ObligationSource {
                    file: "TLAPS.tla".into(),
                    source: TLAPS_MODULE.into(),
                })),
            }
        },
        parsed.has("--prefer-stdlib"),
        Some(lines),
        &mut |warning| {
            not_utf8.check(&warning);
            match format_warning(&warning, is_toolbox) {
                Some(Printed::Out(text)) => io.out(text),
                Some(Printed::Err(text)) => io.err(text),
                None => {}
            }
        },
    );
    match &generated {
        Ok(modules) => not_utf8.check_modules(modules),
        Err(LoadError::Obligation(error)) => not_utf8.check(error),
        _ => {}
    }
    if let Some(paths) = not_utf8.held.into_inner() {
        let named = match paths.as_slice() {
            [path] => path.clone(),
            _ => format!("one of {}", paths.join(", ")),
        };
        return decline(format!(
            "a byte that isn't UTF-8 outside a comment in {named}"
        ));
    }
    match generated {
        Ok(modules) => Ok(Generated::Modules(modules, module_names)),
        Err(LoadError::Missing(file)) => {
            io.err(format!("File \"<unknown>\":\nError: File {} not found\n tlapm ending abnormally with Failure(\"Module.Parser.parse_file\")\n{FAILWITH_FRAME}{LOAD_MAIN_FRAMES}\n", quote_ocaml(&file)));
            if is_toolbox {
                io.err(format_toolbox_message(&[
                    "type:warning".into(),
                    format!("msg:File \"<unknown>\"\n\nFile {file} not found\n\n"),
                ]));
            }
            Ok(Generated::Failed(FAILURE_STATUS))
        }
        Err(LoadError::Archive {
            exception,
            compiled,
        }) if module_names.is_empty() => {
            let call = if compiled {
                "191, characters 18-57"
            } else {
                "192, characters 17-55"
            };
            let error = format!(
                "{exception} CamlinternalLazy.do_force_block in file \"camlinternalLazy.ml\", line 56, characters 4-11\nCalled from CamlinternalLazy.force_lazy_block in file \"camlinternalLazy.ml\" (inlined), line 78, characters 27-67\nCalled from Tlapm_lib__Loader.load_from_zips.check in file \"src/loader.ml\", line 74, characters 19-42\nCalled from Stdlib__List.find_map in file \"list.ml\", line 250, characters 17-20\nCalled from Tlapm_lib__M_save.file_search'' in file \"src/module/m_save.ml\", line 54, characters 14-40\nCalled from Tlapm_lib__M_save.parse_file.(fun) in file \"src/module/m_save.ml\", line {call}\n{LOAD_MAIN_FRAMES}"
            );
            Ok(Generated::Failed(args::runtime_failure(
                io, parsed, &error,
            )?))
        }
        Err(LoadError::Archive { .. }) => {
            decline("the diagnostic tlapm prints when it cannot open an archive")
        }
        Err(LoadError::CannotOpen(error)) => {
            let message = format!("Cannot open file: {error}\nAborting.");
            if is_toolbox {
                io.err(format_toolbox_message(&[
                    "type:warning".into(),
                    format!("msg:{message}"),
                ]));
            } else {
                io.err(format!("{message}\n"));
            }
            io.err("tlapm: Exiting because of the above error.\n".into());
            Ok(Generated::Failed(0))
        }
        Err(LoadError::MissingDependencies(missing)) => {
            io.err(format!(" tlapm ending abnormally with Failure(\"Module.Parser.load_module\")\n{FAILWITH_FRAME}{UNKNOWN_MODULE_FRAMES}\n"));
            if is_toolbox {
                io.err(format_toolbox_message(&[
                    "type:warning".into(),
                    format!("msg:{}", missing.toolbox_message()),
                ]));
            }
            Ok(Generated::Failed(FAILURE_STATUS))
        }
        Err(LoadError::Obligation(ObligationError::Proof {
            failure: Some(failure),
            exception,
            ..
        })) if module_names.is_empty() && failure == "No tokens in file" => {
            let error = format!(
                "{exception}\n{FAILWITH_FRAME}Called from Tlapm_lib__Pco.Make.run in file \"src/pars/pco.ml\", line 264, characters 32-60\nCalled from Tlapm_lib__M_save.really_parse_file in file \"src/module/m_save.ml\", line 84, characters 14-61\n{LOAD_MAIN_FRAMES}"
            );
            Ok(Generated::Failed(args::runtime_failure(
                io, parsed, &error,
            )?))
        }
        Err(LoadError::Unsupported(error)) => Err(error),
        Err(LoadError::Obligation(error)) => Err(get_generation_error(&error)),
    }
}

// tlapm ends with an error in generating or printing an obligation.
fn get_generation_error(error: &ObligationError) -> Decline {
    match error {
        ObligationError::Proof { exception, .. } => Decline(format!(
            "the backtrace tlapm prints as it ends with {exception}"
        )),
        error => get_obligation_error(error),
    }
}

/// The bytes that aren't UTF-8 in the modules read, which read as markers (`bytes::decode`), each
/// by the modules read that hold it, and those of the first that the obligations, a warning or an
/// error hold: which of them holds the one held isn't known. tlapm reads bytes, and read as U+FFFD, two different strings would be
/// one and a theorem that they are equal proved; where no marker is held, as in a comment, the
/// run prints and proves what it would with U+FFFD.
#[derive(Default)]
struct NotUtf8 {
    paths: RefCell<HashMap<u8, Vec<String>>>,
    held: RefCell<Option<Vec<String>>>,
}

impl NotUtf8 {
    fn check(&self, value: &dyn std::fmt::Debug) {
        if self.paths.borrow().is_empty() || self.held.borrow().is_some() {
            return;
        }
        let Some(byte) = bytes::find_marker_in(value).and_then(bytes::get_marked_byte) else {
            return;
        };
        *self.held.borrow_mut() = self.paths.borrow().get(&byte).cloned();
    }

    // What an obligation shows is named before what it hides.
    fn check_modules(&self, modules: &[ModuleObligations]) {
        if self.paths.borrow().is_empty() {
            return;
        }
        for module in modules {
            self.check(&(&module.name, &module.location));
            for obligation in &module.obligations {
                self.check(&(&obligation.location, &obligation.locus));
                self.check(&obligation.text());
                self.check(obligation);
            }
            self.check(module);
        }
    }
}

/// A module's file as tlapm reads it. `Loader` hands tlapm's lexer the text, which it reads in
/// token mode from the start (`Alexer.lex_string`), where it reads a file it finds itself from its
/// module header on (`Alexer.modfile`).
fn read_module(
    io: &Io<'_>,
    found: Found,
    shown: Option<&str>,
    not_utf8: &NotUtf8,
) -> Result<ObligationSource, LoadError> {
    let is_loaded = matches!(found, Found::Loaded(..));
    let (file, bytes) = match found {
        Found::File(file) => {
            let path = PathBuf::from(&file);
            let read = io.call(move |session| {
                if session.get_kind(&path) == FileKind::Directory {
                    return Ok(Vec::new());
                }
                session
                    .read(&path)
                    .ok_or_else(|| session.host().open_failure(&path, false))
            });
            let bytes = match read {
                Ok(bytes) => bytes,
                Err(Some(reason)) => {
                    return Err(LoadError::CannotOpen(format!("{file}: {reason}")));
                }
                Err(None) => {
                    return Err(Decline(format!(
                        "a module file tlapm finds but can't read: {file}"
                    ))
                    .into());
                }
            };
            (file, bytes)
        }
        Found::Loaded(file, bytes) => (file, bytes),
        Found::Stdin(file) => (
            file,
            io.call(|session| session.host().read_stdin())
                .ok_or_else(|| Decline("standard input for tlapm".into()))?,
        ),
    };
    let shown = shown.unwrap_or(&file);
    if let Some(marker) = bytes::find_marker_held(&bytes) {
        return Err(Decline(format!(
            "U+{:X} in {shown}, which TLA Next reads a byte that isn't UTF-8 as",
            u32::from(marker)
        ))
        .into());
    }
    for byte in bytes::get_bytes_not_utf8(&bytes) {
        let mut paths = not_utf8.paths.borrow_mut();
        let read = paths.entry(byte).or_default();
        if !read.iter().any(|path| path == shown) {
            read.push(shown.to_owned());
        }
    }
    if is_loaded && !is_header_first(&bytes) {
        return Err(Decline(format!(
            "what comes before the module header of {}, which tlapm reads as tokens",
            file
        ))
        .into());
    }
    let mut source = bytes::decode(&bytes);
    if !is_loaded && !source.is_empty() && !source.ends_with('\n') {
        source.push('\n');
    }
    if source.contains('\r') {
        source = source.replace("\r\n", "\n").replace('\r', "\n");
    }
    bytes::register_byte_columns(&file, &source);
    Ok(ObligationSource { file, source })
}

/// Whether tlapm's lexer, in token mode from the start, reads only blanks and comments before the
/// module header that `Alexer.modfile` finds.
fn is_header_first(bytes: &[u8]) -> bool {
    let is_header_at = |start: usize| {
        let rest = &bytes[start..];
        let dashes = rest.iter().take_while(|byte| **byte == b'-').count();
        let spaces = rest[dashes..]
            .iter()
            .take_while(|byte| **byte == b' ')
            .count();
        dashes >= 4 && rest[dashes + spaces..].starts_with(b"MODULE")
    };
    let mut index = 0;
    while index < bytes.len() {
        match &bytes[index..] {
            [b' ' | b'\n' | b'\r', ..] => index += 1,
            [b'\\', b'*', ..] => {
                index += bytes[index..]
                    .iter()
                    .position(|byte| matches!(byte, b'\n' | b'\r'))
                    .unwrap_or(bytes.len() - index);
            }
            [b'(', b'*', b'{', ..] => break,
            [b'(', b'*', ..] => {
                let mut depth = 0;
                while index < bytes.len() {
                    match &bytes[index..] {
                        [b'(', b'*', ..] => {
                            depth += 1;
                            index += 2;
                        }
                        [b'*', b')', ..] => {
                            depth -= 1;
                            index += 2;
                            if depth == 0 {
                                break;
                            }
                        }
                        _ => index += 1,
                    }
                }
            }
            _ => break,
        }
    }
    index < bytes.len() && is_header_at(index) && !(0..index).any(is_header_at)
}

struct CheckOptions {
    lines: LineRange,
    is_toolbox: bool,
    is_processing: bool,
    print_all: bool,
    show_fingerprints: bool,
    custom_solver: bool,
    spass: std::cell::OnceCell<Result<tla_next_prover::spass::Executable, DecideError>>,
    show_provers: bool,
    threads: usize,
}

fn check_modules(
    io: &Io<'_>,
    parsed: &Parsed,
    modules: &[ModuleObligations],
    module_names: &[String],
    options: CheckOptions,
) -> Run<i32> {
    let cache_directory = match parsed.get("--cache-dir") {
        Some(values) => values[0].clone(),
        None => io
            .call(|session| session.host().get_variable("TLAPM_CACHE_DIR"))
            .unwrap_or_else(|| ".tlacache".to_owned()),
    };
    let forgotten = parsed.get_integers("--nofpl").unwrap_or(vec![0, 0]);
    let is_nofp = parsed.has("--nofp");
    let version = get_stored_version();
    let mut table = FingerprintTable::new();
    let mut statuses = Vec::new();
    // Tlapm_lib.mkdir_tlaps would make each module's directory at the root.
    if cache_directory.is_empty() {
        return decline("an empty cache directory, which has tlapm write its cache at /");
    }
    if options.is_processing && !read_cache(io, parsed, modules, module_names, &cache_directory) {
        return Ok(0);
    }
    for (index, module) in modules.iter().enumerate() {
        let directory = format!("{cache_directory}/{}.tlaps", module.name);
        let fingerprints_path = format!("{directory}/fingerprints");
        let loaded_path = parsed
            .get("--usefp")
            .map_or(fingerprints_path.clone(), |values| values[0].clone());
        if let Some(status) =
            fingerprints::make_cache_directory(io, parsed, &cache_directory, &directory)?
        {
            return Ok(status);
        }
        if parsed.has("--cleanfp") {
            match io.get_kind(&fingerprints_path) {
                FileKind::Absent => {}
                FileKind::Directory => io.out(format!(
                    "(* did not succeed in removing fingerprints file %S *)%!{fingerprints_path}\n"
                )),
                FileKind::File | FileKind::Other => {
                    remove(io, &fingerprints_path);
                    io.out(format!(
                        "(* fingerprints file {} removed *)\n",
                        quote_ocaml(&fingerprints_path)
                    ));
                }
            }
        }
        let mut loaded_table = None;
        if !parsed.has("--cleanfp") && io.exists(&loaded_path) && module.summary.total != 0 {
            io.out(if is_nofp {
                format!(
                    "(* will not use fingerprints (because of option `--nofp`), but will now load fingerprints from the file `{loaded_path}`, in order to overwrite with the new fingerprints, and then save the results at the end. *)\n"
                )
            } else {
                format!("(* loading fingerprints in {} *)\n", quote_ocaml(&loaded_path))
            });
            if io.get_kind(&loaded_path) == FileKind::Directory {
                return fingerprints::load_failure(io, parsed);
            }
            loaded_table = match fingerprints::load_cache(
                io,
                &mut table,
                &loaded_path,
                parsed.has("--safefp"),
                &version,
                options.is_toolbox,
            )? {
                fingerprints::LoadedCache::Table(table) => table,
                fingerprints::LoadedCache::Fatal => return fingerprints::load_failure(io, parsed),
            };
        }
        if parsed.has("--summary") {
            io.out(format!("{}\n", format_summary(module)));
        }
        if options.is_toolbox {
            let mut messages = String::new();
            for obligation in &module.obligations {
                let fields = if parsed.has("--printallobs") {
                    vec![format!(
                        "obl:{}",
                        obligation
                            .text()
                            .map_err(|error| get_generation_error(&error))?
                    )]
                } else {
                    Vec::new()
                };
                messages.push_str(&format_obligation_message(
                    obligation,
                    "to be proved",
                    fields,
                ));
            }
            messages.push_str(&format_toolbox_message(&[
                "type:obligationsnumber".to_owned(),
                format!("count:{}", module.obligations.len()),
            ]));
            io.err(messages);
        }
        if parsed.has("--strict") {
            let is_targeted = options.lines.start > 0.0 || options.lines.end < f64::INFINITY;
            statuses.extend(check_strictly(
                io,
                module,
                is_targeted,
                parsed.has("--summary"),
            ));
        }
        if !options.is_processing {
            if parsed.has("-C")
                && !parsed.has("--summary")
                && let Some(status) =
                    recheck::run(io, module, &directory, false, options.is_toolbox, parsed)?
            {
                return Ok(status);
            }
            continue;
        }
        let sources = get_history_sources(module_names, &modules[..=index]);
        let now = io.call(|session| get_local_time(session.host()));
        save_history(io, &fingerprints_path, &sources, now);
        if io.get_kind(&fingerprints_path) == FileKind::Directory {
            return fingerprints::directory_write_failure(io, parsed, &fingerprints_path, false);
        }
        let forgotten = (forgotten[0], forgotten[1]);
        let settings = Settings {
            known: KnownResults::new(&table),
            // Prep.already_processed: `nofp_sl - 1 < start && stop < nofp_el + 1`, which wraps.
            is_fingerprinted: Box::new(move |obligation: &PrintedObligation| {
                !is_nofp
                    && !obligation.locus.as_ref().is_some_and(|locus| {
                        add_ocaml(forgotten.0, -1) < i64::from(locus.start_line)
                            && i64::from(locus.end_line) < add_ocaml(forgotten.1, 1)
                    })
            }),
            is_proving: !parsed.has("--noproving"),
            default_methods: parsed.default_methods.clone(),
            flatten_obligations: parsed.flatten_obligations,
            stretch: parsed
                .get("--stretch")
                .and_then(|v| prove_obligations::prep::methods::parse_ocaml_float(&v[0]))
                .unwrap_or(1.0),
            wait_ms: parsed
                .get_integers("--wait")
                .map_or(3000.0, |values| values[0] as f64 * 1000.0),
            smt_logic: parsed
                .get("--smt-logic")
                .map_or_else(|| DEFAULT_SMT_LOGIC.to_owned(), |values| values[0].clone()),
        };
        let paths = ModulePaths {
            theory: format!("{directory}/{}.thy", module.name),
            fingerprints: fingerprints_path,
        };
        let theory_is_directory = io.get_kind(&paths.theory) == FileKind::Directory;
        if theory_is_directory || !(1..=MAXIMUM_THREADS).contains(&options.threads) {
            if loaded_table.is_none() && !table.is_empty() {
                return decline(
                    "the filtered fingerprint table tlapm writes before starting the scheduler",
                );
            }
            write_file(
                io,
                &paths.fingerprints,
                tla_next_prover::tlapm_cache::write_initial_table(loaded_table.as_ref()),
            )?;
            if theory_is_directory {
                return fingerprints::directory_write_failure(io, parsed, &paths.theory, true);
            }
            return invalid_thread_count(io, module, &paths, &settings, &options, parsed);
        }
        let is_failed = prove_module(io, module, &paths, settings, &mut table, &version, &options)?;
        if is_failed && parsed.has("--strict") {
            statuses.push(STRICT_FAILED);
        }
        if is_failed && !parsed.has("--strict") && !options.is_toolbox {
            io.err(format!("{UNPROVED_ENDING}{MODULE_BACKTRACE}\n"));
            return Ok(FAILURE_STATUS);
        }
        if parsed.has("-C")
            && let Some(status) =
                recheck::run(io, module, &directory, true, options.is_toolbox, parsed)?
        {
            return Ok(status);
        }
    }
    Ok([STRICT_FAILED, STRICT_INCOMPLETE, STRICT_EMPTY_TARGET]
        .into_iter()
        .find(|status| statuses.contains(status))
        .unwrap_or(0))
}

fn get_history_sources(module_names: &[String], modules: &[ModuleObligations]) -> Vec<String> {
    module_names
        .iter()
        .chain(modules.iter().map(|module| &module.name))
        .map(|name| format!("{name}.tla"))
        .collect()
}

fn read_cache(
    io: &Io<'_>,
    parsed: &Parsed,
    modules: &[ModuleObligations],
    module_names: &[String],
    cache_directory: &str,
) -> bool {
    for (index, module) in modules.iter().enumerate() {
        let fingerprints = format!("{cache_directory}/{}.tlaps/fingerprints", module.name);
        let loaded = parsed
            .get("--usefp")
            .map_or(fingerprints.clone(), |values| values[0].clone());
        let history = PathBuf::from(format!("{fingerprints}.history"));
        let directory = format!("{cache_directory}/{}.tlaps", module.name);
        let mut paths = vec![
            cache_directory.to_owned(),
            directory.clone(),
            format!("{fingerprints}.tmp"),
            format!("{directory}/{}.thy", module.name),
            fingerprints,
            loaded.clone(),
        ];
        paths.extend(get_history_sources(module_names, &modules[..=index]));
        io.call(move |session| {
            let host = session.host();
            for path in &paths {
                host.kind(Path::new(path));
            }
            if host.kind(Path::new(&loaded)) != FileKind::Absent {
                host.read_bytes(Path::new(&loaded));
            }
            if host.kind(&history) != FileKind::Absent {
                host.list_directory(&history);
            }
        });
    }
    io.call(|session| session.host().is_complete())
}

fn check_strictly(
    io: &Io<'_>,
    module: &ModuleObligations,
    is_targeted: bool,
    is_summary: bool,
) -> Vec<i32> {
    let summary = &module.summary;
    let mut text = String::new();
    if !is_summary {
        for locus in &summary.absent {
            text.push_str(&format!("Missing proof at {}\n", get_locus_text(locus)));
        }
        for locus in &summary.omitted {
            text.push_str(&format!("Omitted proof at {}\n", get_locus_text(locus)));
        }
    }
    let is_incomplete = summary.absent.len() + summary.omitted.len() > 0;
    if is_incomplete {
        text.push_str(&format!(
            "{}[ERROR]: Proof incomplete in module {}: {} missing, {} omitted proof step(s).\n",
            get_at_prefix(module.location.as_ref()),
            quote_ocaml(&module.name),
            summary.absent.len(),
            summary.omitted.len()
        ));
    }
    let is_empty = is_targeted && module.obligations.is_empty();
    if is_empty {
        text.push_str(&format!(
            "{}[ERROR]: No proof obligation found for the selected target.\n",
            get_at_prefix(module.location.as_ref())
        ));
    }
    io.err(text);
    let mut statuses = Vec::new();
    if is_incomplete {
        statuses.push(STRICT_INCOMPLETE);
    }
    if is_empty {
        statuses.push(STRICT_EMPTY_TARGET);
    }
    statuses
}

/// Where tlapm can't make or write its cache, an exception ends it, and it prints the backtrace of
/// where it raised it, which only a run of tlapm knows.
fn get_abnormal_ending(path: &str) -> Decline {
    Decline(format!(
        "the backtrace tlapm prints as it ends where it can't write {path}"
    ))
}

fn remove(io: &Io<'_>, path: &str) {
    let target = PathBuf::from(path);
    io.call(move |session| session.overlay.remove(&target, session.output.host));
}

fn write_file(io: &Io<'_>, path: &str, bytes: Vec<u8>) -> Run<()> {
    let target = PathBuf::from(path);
    if io.call(move |session| session.overlay.write(&target, bytes, session.output.host)) {
        Ok(())
    } else {
        Err(get_abnormal_ending(path))
    }
}

fn pad(value: i64) -> String {
    format!("{value:02}")
}

/// Fpfile.fp_init: copies the fingerprints file and the sources into a new directory of the
/// history, named by the local time, and keeps the latest ten, by shell commands whose failures
/// tlapm ignores. It then writes the fingerprints file, which it can't where a directory is there.
fn save_history(io: &Io<'_>, path: &str, sources: &[String], now: LocalTime) {
    let history = format!("{path}.history");
    let directory = format!(
        "{history}/{}-{}-{}_{}_{}_{}",
        now.year,
        pad(now.month + 1),
        pad(now.day),
        pad(now.hours),
        pad(now.minutes),
        pad(now.seconds),
    );
    let sources = sources.to_vec();
    let (path, history) = (path.to_owned(), PathBuf::from(history));
    io.call(move |session| {
        let host = session.output.host;
        let overlay = &session.overlay;
        let directory = PathBuf::from(directory);
        let now = get_milliseconds(host);
        let name = directory
            .file_name()
            .map(|name| name.to_string_lossy().into_owned());
        let is_listed = overlay.list(&history, now, host).is_some_and(|entries| {
            entries
                .iter()
                .any(|entry| Some(&entry.name) == name.as_ref())
        });
        if !is_listed {
            overlay.set_missing(&directory);
        }
        // mkdir -p, then cp -p of each file there is.
        if !overlay.create_directory(&directory, true, host) {
            return;
        }
        for file in std::iter::once(path.as_str()).chain(sources.iter().map(String::as_str)) {
            let file = Path::new(file);
            if let Some(name) = file.file_name() {
                overlay.copy(file, &directory.join(name), host);
            }
        }
        // rm -rf `ls -1td <history>/* | tail -n +11`: the glob leaves out dotfiles, and ls lists the
        // latest first.
        let Some(mut entries) = overlay.list(&history, now, host) else {
            return;
        };
        entries.retain(|entry| !entry.name.starts_with('.'));
        entries.sort_by(|left: &Entry, right: &Entry| {
            right
                .modified
                .total_cmp(&left.modified)
                .then_with(|| left.name.cmp(&right.name))
        });
        for old in entries.into_iter().skip(HISTORY_SIZE) {
            overlay.remove(&history.join(old.name), host);
        }
    });
}

fn get_milliseconds(host: &dyn Host) -> f64 {
    host.now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0.0, |since| since.as_secs_f64() * 1000.0)
}

struct ModulePaths {
    theory: String,
    fingerprints: String,
}

struct Job {
    spass: Option<tla_next_prover::spass::Executable>,
    position: usize,
    prover: String,
    text: String,
    time_limit_ms: f64,
    uses_alternate_logic: bool,
    is_toolbox: bool,
}

struct BackendResult {
    answer: Answer,
    note: Option<BackendNote>,
    solver_output: Option<String>,
}

type Decided = (usize, Result<BackendResult, String>);

enum BackendNote {
    Text(String),
    IgnoredLogic(String),
    SmtTimeout,
}

fn decide(job: Job, cancel: &Cancel) -> Decided {
    let started = Instant::now();
    let limits = Limits::new(job.time_limit_ms, None, Some(cancel.clone()));
    let decision = match job.spass {
        Some(spass) => tla_next_prover::spass::decide_with(&spass, &job.text, &limits),
        None => tla_next_prover::decide(&job.prover, &job.text, &limits),
    };
    let time_used_ms = started.elapsed().as_secs_f64() * 1000.0;
    let decided = match decision {
        Ok(decision) => {
            let statistic = |name| {
                decision
                    .statistics
                    .iter()
                    .find_map(|(key, value)| match value {
                        Statistic::Text(text) if *key == name => Some(text),
                        _ => None,
                    })
            };
            let stop = statistic("stop").map(String::as_str);
            let installed_solver = matches!(job.prover.as_str(), "cvc3" | "yices" | "verit");
            let solver_output = statistic("output").map_or("", String::as_str);
            let quotes_solver =
                solver_output.starts_with("sat") || solver_output.starts_with("unknown");
            // tlapm runs Zenon with its stderr on tlapm's stdout, and kills it at the time limit.
            // It sends Isabelle's stdout to a file (Prep.isabelle_prove), and Isabelle writes
            // nothing to stderr for a proof it doesn't find.
            let note = match (job.prover.as_str(), decision.verdict, stop) {
                ("smt" | "z3", _, Some("unsupported")) if job.uses_alternate_logic => {
                    Err("an SMT script or tactic outside the native subset for --smt-logic".into())
                }
                ("cvc3" | "yices" | "verit", verdict, _) => {
                    if statistic("errors").is_some_and(|text| !text.is_empty()) {
                        Err(format!(
                            "what {} writes to stderr, which tlapm copies to its stdout",
                            job.prover
                        ))
                    } else if job.is_toolbox
                        && verdict != Verdict::Unsat
                        && stop == Some("answered")
                        && quotes_solver
                        && solver_output != format!("{}\n", verdict.name())
                    {
                        Err(format!(
                            "what tlapm prints where {} answers more than a status",
                            job.prover
                        ))
                    } else {
                        Ok(None)
                    }
                }
                ("spass", _, _) => Ok(statistic(tla_next_prover::spass::STDERR)
                    .filter(|text| !text.is_empty())
                    .cloned()),
                (_, Verdict::Unsat, _) => Ok(None),
                ("zenon", _, Some("exhausted")) => Ok(Some(
                    "Zenon error: exhausted search space without finding a proof\n".to_owned(),
                )),
                ("zenon", _, Some("memory limit")) => Ok(Some(
                    "Zenon error: could not find a proof within the memory size limit\n".to_owned(),
                )),
                ("zenon", _, Some("time limit")) => Ok(None),
                ("zenon", _, stop) => Err(format!(
                    "what Zenon writes where it stops at {}",
                    stop.unwrap_or("no reason")
                )),
                _ => Ok(None),
            };
            let ignored_logic = statistic(tla_next_prover::SMT_IGNORED_LOGIC);
            let starts_with_verdict = if installed_solver || job.prover == "spass" {
                quotes_solver
            } else {
                ignored_logic.is_none()
                    && !decision
                        .statistics
                        .iter()
                        .any(|(name, _)| *name == tla_next_prover::SMT_PARSER_ERRORS)
            };
            note.map(|note| BackendResult {
                answer: Answer::Decided {
                    verdict: decision.verdict,
                    starts_with_verdict,
                    time_used_ms,
                },
                solver_output: (job.prover == "spass" && quotes_solver)
                    .then(|| solver_output.to_owned()),
                note: ignored_logic
                    .map(|logic| BackendNote::IgnoredLogic(logic.clone()))
                    .or_else(|| note.map(BackendNote::Text))
                    .or_else(|| {
                        (job.uses_alternate_logic
                            && matches!(job.prover.as_str(), "smt" | "z3")
                            && stop == Some("time"))
                        .then_some(BackendNote::SmtTimeout)
                    }),
            })
        }
        Err(DecideError::Prover(message)) => Err(format!(
            "what tlapm prints where {} fails: {message}",
            job.prover
        )),
        Err(DecideError::Declined(reason)) => Err(format!("{} declined: {reason}", job.prover)),
    };
    (job.position, decided)
}

struct Pool<'p> {
    capacity: usize,
    submit: Box<dyn FnMut(Job) + 'p>,
    receive: Box<dyn FnMut(Option<Duration>) -> Option<Decided> + 'p>,
}

#[cfg(not(target_arch = "wasm32"))]
fn with_pool<T>(threads: usize, work: impl FnOnce(&mut Pool<'_>) -> Run<T>) -> Run<T> {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::mpsc::Sender;
    const DECIDE_STACK_BYTES: usize = 256 * 1024 * 1024;
    let is_canceled = Arc::new(AtomicBool::new(false));
    let cancel: Cancel = {
        let is_canceled = is_canceled.clone();
        Arc::new(move || is_canceled.load(Ordering::Relaxed))
    };
    std::thread::scope(|scope| {
        let (jobs, received) = channel::<Job>();
        let received = Arc::new(Mutex::new(received));
        let (decided, answers) = channel::<Decided>();
        for worker in 0..threads {
            let received = received.clone();
            let decided: Sender<Decided> = decided.clone();
            let cancel = cancel.clone();
            let spawned = std::thread::Builder::new()
                .name("tla-next decide".into())
                .stack_size(DECIDE_STACK_BYTES)
                .spawn_scoped(scope, move || {
                    loop {
                        let job = received.lock().expect("the jobs").recv();
                        let Ok(job) = job else { break };
                        if decided.send(decide(job, &cancel)).is_err() {
                            break;
                        }
                    }
                });
            if spawned.is_err() {
                if worker == 0 {
                    return with_inline_pool(threads, work);
                }
                break;
            }
        }
        drop(decided);
        let mut pool = Pool {
            capacity: threads,
            submit: Box::new(|job| jobs.send(job).expect("the decide threads")),
            receive: Box::new(|wait| match wait {
                Some(wait) => match answers.recv_timeout(wait) {
                    Ok(answer) => Some(answer),
                    Err(std::sync::mpsc::RecvTimeoutError::Timeout) => None,
                    Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
                        panic!("no decide threads")
                    }
                },
                None => Some(answers.recv().expect("a decide thread")),
            }),
        };
        let result = work(&mut pool);
        drop(pool);
        is_canceled.store(true, Ordering::Relaxed);
        drop(jobs);
        result
    })
}

#[cfg(target_arch = "wasm32")]
use with_inline_pool as with_pool;

fn with_inline_pool<T>(threads: usize, work: impl FnOnce(&mut Pool<'_>) -> Run<T>) -> Run<T> {
    let cancel: Cancel = Arc::new(|| false);
    let waiting = RefCell::new(VecDeque::new());
    let mut completed = None;
    let mut pool = Pool {
        capacity: threads,
        submit: Box::new(|job| waiting.borrow_mut().push_back(job)),
        receive: Box::new(|wait| {
            if let Some(answer) = completed.take() {
                return Some(answer);
            }
            let started = Instant::now();
            let job = waiting
                .borrow_mut()
                .pop_front()
                .expect("a decision submitted");
            let answer = decide(job, &cancel);
            if wait.is_some_and(|wait| started.elapsed() >= wait) {
                completed = Some(answer);
                None
            } else {
                Some(answer)
            }
        }),
    };
    work(&mut pool)
}

fn invalid_thread_count(
    io: &Io<'_>,
    module: &ModuleObligations,
    paths: &ModulePaths,
    settings: &Settings,
    options: &CheckOptions,
    parsed: &Parsed,
) -> Run<i32> {
    let header = prove_obligations::isabelle::encode::proof_theory_header(&module.name)
        .map_err(|error| get_obligation_error(&error))?;
    write_file(io, &paths.theory, header.into_bytes())?;
    let mut cache = Cache::default();
    announce_methods(
        io,
        &module.obligations,
        &mut Prover::new(&module.obligations, &mut cache, settings),
        options,
    )?;
    let (line, end) = if options.threads == 0 {
        (114, 27)
    } else {
        (115, 28)
    };
    let error = format!(
        "File \"src/backend/schedule.ml\", line {line}, characters 2-8: Assertion failed\n\
         Raised at Tlapm_lib__Schedule.run in file \"src/backend/schedule.ml\", line {line}, characters 2-{end}\n\
         Called from Tlapm_lib.process_obs in file \"src/tlapm_lib.ml\", line 240, characters 4-42\n{MODULE_BACKTRACE}"
    );
    args::runtime_failure(io, parsed, &error)
}

fn prove_module(
    io: &Io<'_>,
    module: &ModuleObligations,
    paths: &ModulePaths,
    settings: Settings,
    table: &mut FingerprintTable,
    version: &str,
    options: &CheckOptions,
) -> Run<bool> {
    let is_proving = settings.is_proving;
    let round = with_pool(options.threads.min(module.obligations.len()), |pool| {
        prove_scheduled(io, module, &settings, pool, options)
    })?;
    let attempts: Vec<Vec<ProofAttempt>> = round
        .reports
        .iter()
        .map(|report| {
            report
                .attempts
                .iter()
                .map(|attempt| attempt.attempt.clone())
                .collect()
        })
        .collect();
    let theory = encode_proof_theory(
        &module.name,
        &attempts,
        &module.obligations,
        settings.flatten_obligations,
    )
    .map_err(|error| get_obligation_error(&error))?;
    write_file(io, &paths.theory, theory.into_bytes())?;
    io.out(format!(
        "(* created new {} *)\n",
        quote_ocaml(&paths.theory)
    ));
    let now = io.call(|session| get_local_time(session.host()));
    let bytes = round
        .results
        .save(table, version, now)
        .map_err(|error| get_obligation_error(&error))?;
    let temporary = format!("{}.tmp", paths.fingerprints);
    write_file(io, &temporary, bytes)?;
    fingerprints::rename(io, &temporary, &paths.fingerprints)?;
    io.out(format!(
        "(* fingerprints written in {} *)\n",
        quote_ocaml(&paths.fingerprints)
    ));
    if !is_proving {
        return Ok(false);
    }
    let unproved: Vec<(&Report, &PrintedObligation)> = round
        .reports
        .iter()
        .zip(&module.obligations)
        .filter(|(report, _)| {
            matches!(
                report.status,
                Status::Failed { .. } | Status::Unsupported { .. }
            )
        })
        .collect();
    let mut text = String::new();
    if options.is_toolbox {
        // collect_untreated_obligations prepends each, so they print last first.
        for (report, obligation) in unproved.iter().rev() {
            if report.attempts.is_empty() && !matches!(obligation.kind, ObligationKind::Error(_)) {
                text.push_str(&format_failed_obligation(
                    obligation,
                    "unexpected error",
                    None,
                )?);
            }
        }
    }
    for (_, obligation) in unproved.iter().rev() {
        let sequent =
            print_sequent(&obligation.sequent).map_err(|error| get_obligation_error(&error))?;
        let error = render_doc(
            &format(
                "[ERROR]: @[<v2>Could not prove or check:@,%a@]",
                vec![sequent.into()],
            ),
            35,
        )
        .map_err(|error| get_obligation_error(&error))?;
        text.push_str(&format!(
            "{}{error}\n",
            get_at_prefix(obligation.locus.as_ref())
        ));
    }
    let count = module.obligations.len();
    let total = format!("{count} obligation{}", if count > 1 { "s" } else { "" });
    let prefix = get_at_prefix(module.location.as_ref());
    text.push_str(&if unproved.is_empty() {
        format!("{prefix}[INFO]: All {total} proved.\n")
    } else {
        format!(
            "{prefix}[ERROR]: {}/{total} failed.\nThere were backend errors processing module `{}`.\n",
            unproved.len(),
            quote_ocaml(&module.name)
        )
    });
    io.err(text);
    Ok(!unproved.is_empty())
}

struct Proved {
    reports: Vec<Report>,
    results: KnownResults,
}

struct Progress {
    position: usize,
    method: Method,
    started: Instant,
    wait: Duration,
}

impl Progress {
    fn remaining(&self) -> Duration {
        self.wait.saturating_sub(self.started.elapsed())
    }
}

fn announce_methods(
    io: &Io<'_>,
    obligations: &[PrintedObligation],
    prover: &mut Prover<'_>,
    options: &CheckOptions,
) -> Run<Vec<Option<String>>> {
    let is_toolbox = options.is_toolbox;
    // Prep.make_task: tlapm finds each obligation's methods before it schedules any task, and warns
    // of a pragma it can't read as it goes (Errors.err), leaving that obligation untreated.
    let mut fingerprints = vec![None; obligations.len()];
    for (position, obligation) in obligations.iter().enumerate() {
        let methods = if options.show_provers {
            obligation_methods(
                &obligation.sequent,
                obligation.method.as_ref(),
                prover.default_methods(),
            )
            .map(|methods| {
                let mut names = Vec::new();
                for method in &methods {
                    let name = toolbox_prover(&method.prover);
                    if !names.contains(&name) {
                        names.push(name);
                    }
                }
                io.err(format_toolbox_message(&[
                    "type:obligationprovers".to_owned(),
                    format!("id:{}", obligation.id),
                    format!("provers:{}", names.join(",")),
                ]));
            })
        } else {
            prover.get_methods(position).map(|_| ())
        };
        if methods.is_ok() && options.show_fingerprints && is_toolbox {
            fingerprints[position] = Some(
                get_fingerprint(&obligation.sequent)
                    .map_err(|error| get_obligation_error(&error))?,
            );
        }
        if let Err(ObligationError::Method { message, at }) = methods {
            let text = format!("{}{message}", get_locus_prefix(at.as_ref()));
            io.err(if is_toolbox {
                format_toolbox_message(&["type:warning".to_owned(), format!("msg:{text}")])
            } else {
                format!("{text}\n")
            });
        }
    }
    Ok(fingerprints)
}

// Schedule.run: the tasks in order, each started as a thread is free, its thunks evaluated up to
// the decision it launches, and the rest of a task whose decision fails put first, until all are
// done. tlapm launches all it can before it takes any result, and takes them as they come, so
// where two decisions are in flight together, which comes first depends on timing; the run
// declines where that changes what tlapm prints or writes (`check_race`, `check_notes`).
fn prove_scheduled(
    io: &Io<'_>,
    module: &ModuleObligations,
    settings: &Settings,
    pool: &mut Pool<'_>,
    options: &CheckOptions,
) -> Run<Proved> {
    let is_toolbox = options.is_toolbox;
    let is_proving = settings.is_proving;
    let obligations = &module.obligations;
    let mut cache = Cache::default();
    let mut prover = Prover::new(obligations, &mut cache, settings);
    let fingerprints = announce_methods(io, obligations, &mut prover, options)?;
    let toolbox = |position: usize| {
        is_toolbox.then(|| Toolbox {
            print_all: options.print_all,
            fingerprint: fingerprints[position].as_deref(),
        })
    };
    let mut reports = BTreeMap::new();
    let mut printed = vec![0; obligations.len()];
    let mut tasks: Vec<_> = (0..obligations.len()).map(Task::new).collect();
    let mut waiting: VecDeque<_> = (0..obligations.len()).collect();
    let mut running = Vec::new();
    let mut progress: Option<Progress> = None;
    let mut race = Race::default();
    while reports.len() < obligations.len() {
        while running.len() < pool.capacity
            && progress
                .as_ref()
                .is_none_or(|timer| !timer.remaining().is_zero())
            && let Some(position) = waiting.pop_front()
        {
            let task = &mut tasks[position];
            let mut dispatches = Vec::new();
            let step = prover
                .step_with_probe(task, &mut |attempt_count, method| {
                    let normalized = (is_toolbox && options.print_all).then(|| method.clone());
                    let first_probe = options.spass.get().is_none();
                    let missing = if settings.is_proving
                        && method.prover == "spass"
                        && let Err(DecideError::Prover(message)) = options.spass.get_or_init(|| {
                            if io.call(|session| session.host().has_direct_file_access()) {
                                tla_next_prover::spass::locate()
                            } else {
                                Err(DecideError::Declined(
                                    "the SPASS executable on this tlapm host".into(),
                                ))
                            }
                        }) {
                        Some(message.clone())
                    } else {
                        None
                    };
                    let warning = missing.clone().filter(|_| first_probe);
                    if normalized.is_some() || warning.is_some() {
                        dispatches.push((attempt_count, normalized, warning));
                    }
                    missing
                })
                .map_err(|error| get_obligation_error(&error))?;
            if let Some(Err(DecideError::Declined(reason))) = options.spass.get() {
                return decline(format!("spass declined: {reason}"));
            }
            print_frontend_warnings(io, &mut prover, is_toolbox);
            for (attempt_count, method, warning) in dispatches {
                let attempts = match &step {
                    Step::Settled(report) => &report.attempts[..],
                    _ => task.attempts(),
                };
                print_attempts(
                    io,
                    &attempts[..attempt_count],
                    &obligations[position],
                    &mut printed[position],
                    toolbox(position),
                )?;
                if let Some(method) = method {
                    io.err(format_dispatch(
                        &obligations[position],
                        &method,
                        toolbox(position).unwrap(),
                        "normalized",
                    )?);
                }
                if let Some(warning) = warning {
                    io.err(warning);
                }
            }
            match step {
                Step::Settled(report) => {
                    print_settled(
                        io,
                        &report,
                        &obligations[position],
                        &mut printed[position],
                        toolbox(position),
                        is_proving,
                    )?;
                    reports.insert(position, report);
                }
                Step::Decide(request) => {
                    if options.custom_solver && request.prover == "smt" {
                        return decline("the custom SMT command passed to --solver");
                    }
                    print_attempts(
                        io,
                        task.attempts(),
                        &obligations[position],
                        &mut printed[position],
                        toolbox(position),
                    )?;
                    if let Some(toolbox) = toolbox(position) {
                        let (_, method) = prover
                            .pending_method(task)
                            .map_err(|error| get_obligation_error(&error))?;
                        if settings.wait_ms <= 0.0 {
                            io.err(format_dispatch(
                                &obligations[position],
                                &method,
                                toolbox,
                                "being proved",
                            )?);
                        } else if method.rlimit.is_none() {
                            // A Z3 resource budget counts solver steps. The port's elapsed time
                            // does not measure how long the corresponding Z3 run took.
                            progress = Some(Progress {
                                position,
                                method,
                                started: Instant::now(),
                                wait: Duration::from_secs_f64(settings.wait_ms / 1000.0),
                            });
                        }
                    }
                    let spass = if request.prover == "spass" {
                        options
                            .spass
                            .get()
                            .and_then(|result| result.as_ref().ok())
                            .cloned()
                    } else {
                        None
                    };
                    (pool.submit)(Job {
                        spass,
                        position,
                        prover: request.prover,
                        text: request.text,
                        time_limit_ms: request.time_limit_ms,
                        uses_alternate_logic: settings.smt_logic != DEFAULT_SMT_LOGIC,
                        is_toolbox,
                    });
                    running.push(position);
                }
            }
        }
        if running.is_empty() {
            continue;
        }
        if running.len() > 1 {
            if is_toolbox {
                return decline(
                    "toolbox messages of two decisions in flight at once, whose order depends on timing",
                );
            }
            race.check(&mut prover, &running, &waiting, &tasks)?;
        }
        let (position, decided) = if let Some(timer) = &progress {
            match (pool.receive)(Some(timer.remaining())) {
                Some(answer) => answer,
                None => {
                    let position = timer.position;
                    io.err(format_dispatch(
                        &obligations[position],
                        &timer.method,
                        toolbox(position).expect("a toolbox progress report"),
                        "being proved",
                    )?);
                    progress = None;
                    continue;
                }
            }
        } else {
            (pool.receive)(None).expect("a decision without a progress deadline")
        };
        let awaiting_progress = progress.take().is_some();
        running.retain(|active| *active != position);
        let task = &mut tasks[position];
        let (fingerprint, method) = prover
            .pending_method(task)
            .map_err(|error| get_obligation_error(&error))?;
        let BackendResult {
            answer,
            note,
            solver_output,
        } = decided.map_err(Decline)?;
        let note = match note {
            Some(BackendNote::IgnoredLogic(logic)) => {
                let line = prover
                    .smt_logic_line(task)
                    .map_err(|error| get_obligation_error(&error))?;
                Some(format!(
                    "; ignoring unsupported logic {logic} line: {line} position: 0\n"
                ))
            }
            Some(BackendNote::SmtTimeout) => {
                if awaiting_progress && let Some(toolbox) = toolbox(position) {
                    io.err(format_dispatch(
                        &obligations[position],
                        &method,
                        toolbox,
                        "being proved",
                    )?);
                }
                None
            }
            Some(BackendNote::Text(text)) => Some(text),
            None => None,
        };
        if let Some(note) = &note {
            io.out(note.clone());
        }
        race.record(task, &fingerprint, &method.prover, &answer, note);
        let answered = prover
            .answer_with_output(task, answer, solver_output)
            .map_err(|error| get_obligation_error(&error))?;
        print_frontend_warnings(io, &mut prover, is_toolbox);
        match answered {
            Some(report) => {
                print_settled(
                    io,
                    &report,
                    &obligations[position],
                    &mut printed[position],
                    toolbox(position),
                    is_proving,
                )?;
                reports.insert(position, report);
            }
            None => {
                print_attempts(
                    io,
                    task.attempts(),
                    &obligations[position],
                    &mut printed[position],
                    toolbox(position),
                )?;
                waiting.push_front(position);
            }
        }
    }
    race.check_outcomes()?;
    Ok(Proved {
        reports: reports.into_values().collect(),
        results: prover.into_results(),
    })
}

fn print_frontend_warnings(io: &Io<'_>, prover: &mut Prover<'_>, is_toolbox: bool) {
    for warning in prover.take_warnings() {
        match format_warning(&warning, is_toolbox) {
            Some(Printed::Out(text)) => io.out(text),
            Some(Printed::Err(text)) => io.err(text),
            None => {}
        }
    }
}

// The toolbox messages of the attempts not printed yet, as Toolbox.print_old_res prints a reused
// one and print_new_res a new one.
fn print_attempts(
    io: &Io<'_>,
    attempts: &[Attempt],
    obligation: &PrintedObligation,
    printed: &mut usize,
    toolbox: Option<Toolbox<'_>>,
) -> Run<()> {
    for attempt in &attempts[(*printed).min(attempts.len())..] {
        if let Some(reason) = attempt
            .is_skipped
            .then_some(attempt.reason.as_deref())
            .flatten()
        {
            return decline(format!(
                "a method TLA Next can't try as tlapm does: {reason}"
            ));
        }
        // Errors.warn writes the warning on stderr before the toolbox message.
        if attempt.attempt.method.prover == "cooper" && !attempt.attempt.is_reused {
            io.err(format!("{COOPER_WARNING}\n\n"));
        }
        if let Some(toolbox) = toolbox {
            io.err(format_attempt(obligation, attempt, toolbox)?);
        }
    }
    *printed = attempts.len();
    Ok(())
}

fn print_settled(
    io: &Io<'_>,
    report: &Report,
    obligation: &PrintedObligation,
    printed: &mut usize,
    toolbox: Option<Toolbox<'_>>,
    is_proving: bool,
) -> Run<()> {
    if let Status::Unsupported { reason } = &report.status
        && (is_proving || !reason.is_empty())
    {
        return decline(format!(
            "an obligation TLA Next can't prove as tlapm does: {reason}"
        ));
    }
    print_attempts(io, &report.attempts, obligation, printed, toolbox)?;
    if let Some(toolbox) = toolbox {
        if report.status == Status::Trivial {
            let mut fields = vec!["prover:tlapm".to_owned(), "already:false".to_owned()];
            if toolbox.print_all {
                let refused = report
                    .attempts
                    .iter()
                    .any(|attempt| is_frontend(&attempt.attempt.method.prover));
                fields.push(format!(
                    "obl:{}",
                    format_normalized(obligation, Normalized::Trivial { refused }, false,)?
                ));
            }
            io.err(toolbox.message(obligation, "trivial", fields));
        } else if matches!(obligation.kind, ObligationKind::Error(_)) {
            io.err(format_failed_obligation(
                obligation,
                "user error",
                toolbox.fingerprint,
            )?);
        }
    }
    Ok(())
}

#[derive(Default)]
struct Race {
    is_racing: bool,
    heads: Vec<(String, Vec<String>)>,
    numbering: HashMap<usize, bool>,
    notes: HashMap<String, HashSet<usize>>,
    theorems: HashSet<usize>,
    outcomes: HashMap<(String, String), Vec<(usize, bool)>>,
}

impl Race {
    fn check(
        &mut self,
        prover: &mut Prover<'_>,
        running: &[usize],
        waiting: &VecDeque<usize>,
        tasks: &[Task],
    ) -> Run<()> {
        self.is_racing = true;
        if self.heads.is_empty() {
            for position in 0..tasks.len() {
                let head = match prover.get_methods(position) {
                    Ok(head) => head,
                    Err(ObligationError::Method { .. }) => (String::new(), Vec::new()),
                    Err(error) => return Err(get_obligation_error(&error)),
                };
                self.heads.push(head);
            }
        }
        let pending: Vec<(usize, usize)> = running
            .iter()
            .chain(waiting)
            .map(|&position| (position, prover.get_next(&tasks[position])))
            .collect();
        for &active in running {
            let (active_fingerprint, methods) = &self.heads[active];
            let active_method = &methods[prover.get_next(&tasks[active]) - 1];
            for (position, next) in &pending {
                let (fingerprint, provers) = &self.heads[*position];
                if *position != active
                    && fingerprint == active_fingerprint
                    && provers[(*next).min(provers.len())..].contains(active_method)
                {
                    return decline(
                        "two obligations with one fingerprint, where the order decisions come back in decides what one reuses",
                    );
                }
            }
        }
        let mut numbered = Vec::new();
        for (position, next) in &pending {
            let provers = &self.heads[*position].1;
            if !provers[(*next).min(provers.len())..]
                .iter()
                .any(|later| is_smt_lib(later))
            {
                continue;
            }
            let is_numbering = match self.numbering.get(position) {
                Some(is_numbering) => *is_numbering,
                None => {
                    // An obligation whose frontend refused it, or whose pragma tlapm can't
                    // read, sends nothing.
                    let is_numbering = match prover.is_numbering(*position) {
                        Err(ObligationError::Prover(_) | ObligationError::Method { .. }) => false,
                        numbering => numbering.map_err(|error| get_obligation_error(&error))?,
                    };
                    self.numbering.insert(*position, is_numbering);
                    is_numbering
                }
            };
            if is_numbering {
                numbered.push(*position);
            }
        }
        if numbered.len() > 1 && numbered.iter().any(|position| running.contains(position)) {
            return decline(
                "CASE errors the SMT encoder numbers in the order decisions come back in",
            );
        }
        Ok(())
    }

    fn record(
        &mut self,
        task: &Task,
        fingerprint: &str,
        prover: &str,
        answer: &Answer,
        note: Option<String>,
    ) {
        let position = task.position;
        if let Some(note) = note {
            self.notes.entry(note).or_default().insert(position);
        }
        let is_proved = matches!(
            answer,
            Answer::Decided {
                verdict: Verdict::Unsat,
                ..
            }
        );
        if is_proved && prover == "isabelle" {
            self.theorems.insert(position);
        }
        self.outcomes
            .entry((fingerprint.to_owned(), prover.to_owned()))
            .or_default()
            .push((position, is_proved));
    }

    // Where decisions were ever in flight together: back ends' notes of different texts, which tlapm
    // copies as they come, Isabelle's proofs, which it writes to the theory as they come, and
    // different results of one fingerprint and prover, of which the fingerprints file keeps the
    // last.
    fn check_outcomes(&self) -> Run<()> {
        if !self.is_racing {
            return Ok(());
        }
        let tasks: HashSet<usize> = self.notes.values().flatten().copied().collect();
        if self.notes.len() > 1 && tasks.len() > 1 {
            return decline(
                "back ends' notes, which tlapm copies in the order decisions come back in",
            );
        }
        if self.theorems.len() > 1 {
            return decline(
                "Isabelle's proofs, which tlapm writes in the order decisions come back in",
            );
        }
        for outcomes in self.outcomes.values() {
            let tasks: HashSet<usize> = outcomes.iter().map(|(position, _)| *position).collect();
            let results: HashSet<bool> = outcomes.iter().map(|(_, is_proved)| *is_proved).collect();
            if tasks.len() > 1 && results.len() > 1 {
                return decline(
                    "results of one fingerprint, of which the fingerprints file keeps the one that comes back last",
                );
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
struct Toolbox<'a> {
    print_all: bool,
    fingerprint: Option<&'a str>,
}

impl Toolbox<'_> {
    fn message(
        self,
        obligation: &PrintedObligation,
        status: &str,
        mut fields: Vec<String>,
    ) -> String {
        if let Some(fp) = self.fingerprint {
            fields.insert(0, format!("fp:{fp}"));
        }
        format_obligation_message(obligation, status, fields)
    }
}

fn toolbox_prover(name: &str) -> &str {
    if name == "cvc3" { "cvc4" } else { name }
}

fn method_timeout(method: &Method) -> f64 {
    match method.prover.as_str() {
        "cooper" | "fail" | "trivial" => f64::INFINITY,
        _ => method.time_limit_ms / 1000.0,
    }
}

fn format_dispatch(
    obligation: &PrintedObligation,
    method: &Method,
    toolbox: Toolbox<'_>,
    status: &str,
) -> Run<String> {
    let mut fields = Vec::new();
    let progress = status == "being proved";
    if progress {
        fields.push(format!("prover:{}", toolbox_prover(&method.prover)));
    }
    let mut meth = Vec::new();
    let timeout = method_timeout(method);
    if progress {
        if matches!(method.prover.as_str(), "zenon" | "ls4" | "zipper") {
            meth.push(format!("({} s)", format_general(timeout)));
        } else if let Some(tactic) = &method.tactic {
            meth.push(tactic.clone());
        }
    }
    if timeout != 0.0 {
        meth.push(format!("time-limit: {}", format_general(timeout)));
    }
    if !meth.is_empty() {
        fields.push(format!("meth:{}", meth.join("; ")));
    }
    let text = format_normalized(
        obligation,
        Normalized::Expanded,
        !progress && method.prover == "ls4",
    )?;
    fields.push(format!("obl:{}{text}", if progress { "\n" } else { "" }));
    Ok(toolbox.message(obligation, status, fields))
}

#[derive(Clone, Copy)]
enum Normalized {
    Trivial {
        refused: bool,
    },
    /// Prep.normalize_expand, for a new failure.
    Expanded,
    /// Toolbox.normalize, which keeps pragmas, for a reused one.
    Reused,
    /// Prep.normalize_expr, as far as a frontend that refused the obligation got.
    Refused,
}

// A failed obligation as tlapm prints it: with each fact that holds only now marked where a
// temporal method (Method.is_temporal: LS4) failed it.
fn format_normalized(
    obligation: &PrintedObligation,
    normalized: Normalized,
    is_temporal: bool,
) -> Run<String> {
    let normalize = || match normalized {
        Normalized::Expanded | Normalized::Trivial { refused: false } => normalize_expand(
            &obligation.sequent,
            obligation.method.as_ref(),
            None,
            obligation.is_enabled_axioms_sound,
            None,
            &mut |_| {},
        ),
        Normalized::Reused => normalize_sequent(&expand_defs(&obligation.sequent, false)?),
        Normalized::Refused | Normalized::Trivial { refused: true } => {
            normalize_sequent(&expand_defs(&obligation.sequent, true)?)
        }
    };
    let mut sequent = normalize().map_err(|error| get_obligation_error(&error))?;
    if let Normalized::Trivial { refused } = normalized {
        if refused {
            use prove_obligations::expression::{Builtin, ExprCore, expr};
            sequent.active = expr(ExprCore::Internal {
                builtin: Builtin::FALSE,
            });
        }
        reveal_trivial_fact(&mut sequent).map_err(|error| get_obligation_error(&error))?;
    }
    let text =
        format_obligation(&sequent, is_temporal).map_err(|error| get_obligation_error(&error))?;
    Ok(format!("{text}\n"))
}

fn format_attempt(
    obligation: &PrintedObligation,
    attempt: &Attempt,
    toolbox: Toolbox<'_>,
) -> Run<String> {
    if !attempt.attempt.is_reused
        && attempt.reason.as_deref() == Some(prove_obligations::smt::UNEXPECTED_ERROR)
    {
        return decline("the backtrace tlapm prints for an unexpected SMT backend exception");
    }
    let method = &attempt.attempt.method;
    let is_cooper = method.prover == "cooper";
    let timeout = method_timeout(method);
    let times = if timeout == 0.0 {
        String::new()
    } else {
        match attempt.time_used_ms {
            None => format!("time-limit: {}", format_general(timeout)),
            Some(used) => {
                let used = used / 1000.0;
                format!(
                    "time-limit: {}; time-used: {used:.1} ({:.0}%)",
                    format_general(timeout),
                    100.0 * used / timeout
                )
            }
        }
    };
    let meth = [method.tactic.clone().unwrap_or_default(), times]
        .into_iter()
        .filter(|part| !part.is_empty())
        .collect::<Vec<_>>()
        .join("; ");
    let is_smt = is_smt_lib(&method.prover);
    let note = match (
        attempt.reason.as_deref(),
        attempt.verdict,
        &attempt.solver_output,
    ) {
        (Some("false"), _, Some(output)) => {
            format!("(* SMT failed with status = {output} *)\n")
        }
        (Some("false"), Some(verdict), None) if is_smt && attempt.starts_with_verdict => {
            format!("(* SMT failed with status = {}\n *)\n", verdict.name())
        }
        _ => String::new(),
    };
    let is_proved = attempt.attempt.is_proved;
    let is_reused = attempt.attempt.is_reused;
    // A frontend's only result is a refusal (Prep.normalize_expand's NotTried).
    let is_refused = is_frontend(&method.prover);
    let mut fields = vec![format!("prover:{}", toolbox_prover(&method.prover))];
    if !meth.is_empty() {
        fields.push(format!("meth:{meth}"));
    }
    if let Some(reason) = &attempt.reason {
        fields.push(format!("reason:{reason}"));
    }
    fields.push(format!("already:{is_reused}"));
    if !is_proved || toolbox.print_all {
        let (lead, normalized) = if is_reused {
            (String::new(), Normalized::Reused)
        } else if is_refused {
            (
                format!(
                    "{}\nObligation:\n\n",
                    attempt.reason.as_deref().unwrap_or_default()
                ),
                Normalized::Refused,
            )
        } else if is_cooper {
            (format!("\n\\* {COOPER_WARNING}\n\n"), Normalized::Expanded)
        } else {
            (format!("\n{note}"), Normalized::Expanded)
        };
        fields.push(format!(
            "obl:{lead}{}",
            format_normalized(obligation, normalized, method.prover == "ls4",)?
        ));
    }
    Ok(toolbox.message(
        obligation,
        if is_proved { "proved" } else { "failed" },
        fields,
    ))
}

fn format_failed_obligation(
    obligation: &PrintedObligation,
    reason: &str,
    fingerprint: Option<&str>,
) -> Run<String> {
    let text = obligation
        .text()
        .map_err(|error| get_generation_error(&error))?;
    Ok(Toolbox {
        print_all: true,
        fingerprint,
    }
    .message(
        obligation,
        "failed",
        vec![
            "prover:fail".to_owned(),
            "meth:time-limit: inf".to_owned(),
            format!("reason:{reason}"),
            "already:false".to_owned(),
            format!("obl:{text}"),
        ],
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_each_option_with_its_values_and_keeps_repeated_options_in_order() {
        let args = [
            "-I",
            "a",
            "--toolbox",
            "-1",
            "3",
            "A.tla",
            "-N",
            "-I",
            "b",
            "B.tla",
        ];
        let parsed = Parsed::parse(&args.map(String::from));
        assert!(parsed.error.is_none() && parsed.has("-N"));
        assert_eq!(parsed.positionals, ["A.tla", "B.tla"]);
        assert_eq!(parsed.get_integers("--toolbox"), Some(vec![-1, 3]));
        assert_eq!(parsed.get("-I"), Some(["b".to_owned()].as_slice()));
        let directories: Vec<_> = parsed
            .options
            .iter()
            .filter(|(key, _)| key == "-I")
            .map(|(_, values)| values[0].as_str())
            .collect();
        assert_eq!(directories, ["a", "b"]);

        let incomplete = Parsed::parse(&["A.tla", "--toolbox", "3"].map(String::from));
        assert_eq!(
            incomplete.error.as_deref(),
            Some("option '--toolbox' needs an argument")
        );
        assert_eq!(incomplete.get_integers("--toolbox"), None);
    }

    #[test]
    fn formats_a_number_as_c_does_with_g() {
        let cases = [
            (5.0, "5"),
            (10.0, "10"),
            (0.5, "0.5"),
            (1.234_567_8, "1.23457"),
            (123_456.0, "123456"),
            (1_234_567.0, "1.23457e+06"),
            (0.0001, "0.0001"),
            (0.000_012_3, "1.23e-05"),
            (f64::INFINITY, "inf"),
            (100.0, "100"),
            (999_999.5, "1e+06"),
        ];
        for (value, expected) in cases {
            assert_eq!(format_general(value), expected, "{value}");
        }
    }

    #[test]
    fn finds_a_directory_as_node_does() {
        let cases = [
            ("Proofs.tla", "."),
            ("sub/Proofs.tla", "sub"),
            ("/Proofs.tla", "/"),
            ("a//b", "a/"),
            ("/a/b/", "/a"),
            ("", "."),
        ];
        for (path, expected) in cases {
            assert_eq!(get_dirname(path), expected, "{path}");
        }
        assert_eq!(join_paths("/usr/bin/", "tlapm"), "/usr/bin/tlapm");
        assert_eq!(join_paths("", "tlapm"), "tlapm");
        assert_eq!(join_paths(".", "tlapm"), "tlapm");
        assert_eq!(join_paths("a/../..", "tlapm"), "../tlapm");
        assert_eq!(join_paths("/", "lib/tlapm/stdlib"), "/lib/tlapm/stdlib");
    }

    #[test]
    fn reads_an_integer_as_ocamls_int_of_string_does() {
        let cases = [
            ("42", Some(42)),
            ("-7", Some(-7)),
            ("+7", Some(7)),
            ("1_000", Some(1000)),
            ("0x1F", Some(31)),
            ("0o17", Some(15)),
            ("0b101", Some(5)),
            ("0u12", Some(12)),
            ("-0x1", Some(-1)),
            ("4611686018427387903", Some(OCAML_MAX_INT)),
            ("-4611686018427387904", Some(-OCAML_MAX_INT - 1)),
            ("4611686018427387904", None),
            ("0x4000000000000000", Some(-OCAML_MAX_INT - 1)),
            ("0x7FFFFFFFFFFFFFFF", Some(-1)),
            ("0x8000000000000000", None),
            ("_1", None),
            ("1x", None),
            ("", None),
            ("-", None),
            ("0x", None),
            (" 1", None),
            ("1.0", None),
        ];
        for (text, expected) in cases {
            assert_eq!(parse_int(text), expected, "{text}");
        }
        assert_eq!(add_ocaml(OCAML_MAX_INT, 1), -OCAML_MAX_INT - 1);
        assert_eq!(add_ocaml(-OCAML_MAX_INT - 1, -1), OCAML_MAX_INT);
    }

    #[test]
    fn quotes_as_ocaml_and_the_shell_do() {
        assert_eq!(
            quote_ocaml("a\"b\\c\n\u{e9}"),
            "\"a\\\"b\\\\c\\n\\195\\169\""
        );
        assert_eq!(quote_shell_argument("Spec.tla"), "Spec.tla");
        assert_eq!(quote_shell_argument(""), "''");
        assert_eq!(quote_shell_argument("it's"), "'it'\\''s'");
    }
}
