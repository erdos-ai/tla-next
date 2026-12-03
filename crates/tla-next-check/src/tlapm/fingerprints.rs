use super::args::{argument_failure, argument_trace};
use super::{
    Decline, FileKind, FingerprintTable, Io, Parsed, Path, PathBuf, Run, format_general,
    format_toolbox_message, get_abnormal_ending, get_local_time, get_milliseconds,
    load_fingerprints, quote_ocaml, save_history, write_file,
};
use prove_obligations::marshal::{MarshalValue, input_error, read_marshaled};
use std::fmt::Write;

const MAGIC: i64 = 20210223;
const OLD_MAGIC: i64 = 20101013;

const FIELDS: [&str; 23] = [
    "Trivial",
    "Zenon",
    "Isabelle",
    "SMT",
    "Cooper",
    "Yices",
    "Z3",
    "CVC3",
    "Smt2lib",
    "Smt2z3",
    "Smt3",
    "Z33",
    "Cvc33",
    "Yices3",
    "Verit",
    "Spass",
    "Tptp",
    "LS4",
    "ExpandENABLED",
    "ExpandCdot",
    "Lambdify",
    "ENABLED axioms",
    "LevelComparison",
];

fn fields(value: &MarshalValue) -> Option<&[MarshalValue]> {
    match value {
        MarshalValue::Block(block) => Some(&block.fields),
        _ => None,
    }
}

fn text(value: &MarshalValue) -> Option<&str> {
    match value {
        MarshalValue::Text(s) => Some(s),
        _ => None,
    }
}

fn integer(value: &MarshalValue) -> Option<i64> {
    match value {
        MarshalValue::Int(n) => Some(*n),
        _ => None,
    }
}

fn floatomega(value: &MarshalValue) -> Option<String> {
    if value == &MarshalValue::Int(0) {
        return Some("infinity".to_owned());
    }
    let [MarshalValue::Float(f)] = fields(value)? else {
        return None;
    };
    Some(format_general(**f))
}

fn method(value: &MarshalValue) -> Option<String> {
    const SIMPLE: [&str; 13] = [
        "Smt",
        "Yices",
        "Z3",
        "Cooper",
        "Sorry",
        "Fail",
        "ExpandENABLED",
        "Auto-expand definitions",
        "ExpandCdot",
        "Lambdify definitions",
        "ENABLED axioms",
        "Level Comparison",
        "Trivial backend",
    ];
    const TIMED: [&str; 15] = [
        "SmtT", "YicesT", "Z3T", "Cvc3T", "Smt2lib", "Smt2z3", "Smt3", "Z33", "Cvc33", "Yices3",
        "Verit", "Zipper", "Spass", "Tptp", "LS4",
    ];
    if let MarshalValue::Int(i) = value {
        return SIMPLE
            .get(usize::try_from(*i).ok()?)
            .map(|s| (*s).to_owned());
    }
    let MarshalValue::Block(b) = value else {
        return None;
    };
    let [argument] = b.fields.as_slice() else {
        return None;
    };
    Some(match b.tag {
        0 => {
            let [limit, tactic] = fields(argument)? else {
                return None;
            };
            format!(
                "Isabelle {{timeout = {}; tactic = {}}}",
                floatomega(limit)?,
                quote_ocaml(text(tactic)?)
            )
        }
        1 => {
            let [MarshalValue::Float(limit), fallback] = fields(argument)? else {
                return None;
            };
            format!(
                "Zenon {{timeout = {}; fallback = {}}}",
                format_general(**limit),
                method(fallback)?
            )
        }
        4 => format!("Z3T{})", floatomega(argument)?),
        n => format!(
            "{} ({})",
            TIMED.get(usize::from(n) - 2)?,
            floatomega(argument)?
        ),
    })
}

fn status(value: &MarshalValue) -> Option<String> {
    if value == &MarshalValue::Int(0) {
        return Some("Trivial".to_owned());
    }
    let [outcome, prover] = fields(value)? else {
        return None;
    };
    let prover = method(prover)?;
    match outcome {
        MarshalValue::Int(0) => Some(format!("RSucc ({prover})")),
        MarshalValue::Int(1) => Some(format!("RInt ({prover})")),
        other => {
            let [reason] = fields(other)? else {
                return None;
            };
            let reason = if reason == &MarshalValue::Int(0) {
                "No reason".to_owned()
            } else {
                let [why] = fields(reason)? else { return None };
                match why {
                    MarshalValue::Int(0) => "False".to_owned(),
                    MarshalValue::Int(1) => "Timeout".to_owned(),
                    why => {
                        let [message] = fields(why)? else { return None };
                        format!("Cantwork ({})", quote_ocaml(text(message)?))
                    }
                }
            };
            Some(format!("Fail ({reason}, {prover})"))
        }
    }
}

fn print_entry(out: &mut String, entry: &MarshalValue) -> Option<()> {
    let [result, date, pm, zenon, isa] = fields(entry)? else {
        return None;
    };
    let [y, m, d, hr, min, sec] = fields(date)? else {
        return None;
    };
    writeln!(out, "    status = {}", status(result)?).ok()?;
    writeln!(
        out,
        "    date = {:04}-{:02}-{:02}T{:02}:{:02}:{:02}",
        integer(y)?,
        integer(m)?.checked_add(1)?,
        integer(d)?,
        integer(hr)?,
        integer(min)?,
        integer(sec)?
    )
    .ok()?;
    for (name, version) in [("tlapm", pm), ("zenon", zenon), ("isabelle", isa)] {
        writeln!(out, "    {name} version = {}", quote_ocaml(text(version)?)).ok()?;
    }
    Some(())
}

fn print_file(bytes: &[u8]) -> Option<(String, Option<&'static str>)> {
    let (magic, offset) = read_marshaled(bytes, 0).ok()?;
    let magic = integer(&magic)?;
    let mut out = format!("Magic number = {magic}\n");
    if magic != MAGIC {
        out.push_str("Fingerprintf file has wrong magic number. Stopping.\n");
        return Some((out, None));
    }
    let (value, mut offset) = read_marshaled(bytes, offset).ok()?;
    let MarshalValue::Block(version) = value else {
        return None;
    };
    if version.tag > 0 {
        out.push_str("Fingerprint file is from a newer version of tlapm. Stopping.\n");
        return Some((out, None));
    }
    let [table] = version.fields.as_slice() else {
        return None;
    };
    let buckets = fields(fields(table)?.get(1)?)?;
    out.push_str("Fingerprints version = 13\n=========== Hashtable\n");
    for mut node in buckets {
        while node != &MarshalValue::Int(0) {
            let [key, record, next] = fields(node)? else {
                return None;
            };
            writeln!(out, "  {} :", text(key)?).ok()?;
            let record = fields(record)?;
            if record.len() != FIELDS.len() {
                return None;
            }
            for (label, field) in FIELDS.iter().zip(record) {
                if field != &MarshalValue::Int(0) {
                    let [entry] = fields(field)? else { return None };
                    writeln!(out, "    {label}:").ok()?;
                    print_entry(&mut out, entry)?;
                }
            }
            node = next;
        }
    }
    out.push_str("=========== Incremental lines\n");
    while offset < bytes.len() {
        if let Some(exception) = input_error(&bytes[offset..]) {
            return Some((out, Some(exception)));
        }
        let (line, next) = read_marshaled(bytes, offset).ok()?;
        offset = next;
        let [key, mut_list] = fields(&line)? else {
            return None;
        };
        writeln!(out, "  {} :", text(key)?).ok()?;
        let mut list = mut_list;
        while list != &MarshalValue::Int(0) {
            let [entry, next] = fields(list)? else {
                return None;
            };
            print_entry(&mut out, entry)?;
            list = next;
        }
    }
    (offset == bytes.len()).then_some((out, None))
}

fn read_bytes(io: &Io<'_>, path: &str) -> Run<Vec<u8>> {
    let file = PathBuf::from(path);
    io.call(move |s| s.read(&file))
        .ok_or_else(|| Decline(format!("a fingerprints file tlapm can't read: {path}")))
}

pub(super) fn print_fingerprints(
    io: &Io<'_>,
    path: &str,
    before: &[(String, Vec<String>)],
) -> Run<i32> {
    let kind = io.get_kind(path);
    let open_trace = argument_trace!(
        "Raised by primitive operation at Stdlib.open_in_gen in file \"stdlib.ml\", line 405, characters 28-54\n",
        "Called from Stdlib.open_in_bin in file \"stdlib.ml\" (inlined), line 413, characters 2-47\n",
        "Called from Tlapm_lib__Fpfile.print in file \"src/backend/fpfile.ml\", line 853, characters 13-29\n",
        "Called from Tlapm_lib__Tlapm_args.print_fp in file \"src/tlapm_args.ml\", line 87, characters 2-26\n"
    );
    let file = PathBuf::from(path);
    let bytes = io.call(move |s| s.read(&file));
    if bytes.is_none() && kind != FileKind::Directory {
        let name = PathBuf::from(path);
        let reason = io
            .call(move |s| s.host().open_failure(&name, false))
            .or_else(|| (kind == FileKind::Absent).then(|| "No such file or directory".to_owned()))
            .ok_or_else(|| Decline(format!("a fingerprints file tlapm can't read: {path}")))?;
        return argument_failure(
            io,
            before,
            &format!(
                "Sys_error({})\n{open_trace}",
                quote_ocaml(&format!("{path}: {reason}"))
            ),
        );
    }
    let frame = argument_trace!(
        "Called from Tlapm_lib__Tlapm_args.print_fp in file \"src/tlapm_args.ml\", line 87, characters 2-26\n"
    );
    let fail = |exception: &str, line: usize| {
        argument_failure(
            io,
            before,
            &format!(
                "{exception}\nRaised by primitive operation at Tlapm_lib__Fpfile.print in file \"src/backend/fpfile.ml\", line {line}, characters 16-39\n{frame}"
            ),
        )
    };
    if kind == FileKind::Directory {
        return fail("Sys_error(\"Is a directory\")", 858);
    }
    let bytes = bytes.expect("read above");
    if let Some(exception) = input_error(&bytes) {
        return fail(exception, 858);
    }
    if let Ok((MarshalValue::Int(MAGIC), offset)) = read_marshaled(&bytes, 0)
        && let Some(exception) = input_error(&bytes[offset..])
    {
        io.out(format!("Magic number = {MAGIC}\n"));
        let error = format!(
            "{exception}\nRaised by primitive operation at Tlapm_lib__Fpfile.print in file \"src/backend/fpfile.ml\", line 864, characters 12-35\n{frame}"
        );
        return argument_failure(io, before, &error);
    }
    let (output, error) = print_file(&bytes)
        .ok_or_else(|| Decline(format!("a fingerprints file tlapm cannot print: {path}")))?;
    io.out(output);
    if let Some(exception) = error {
        let error = format!(
            "{exception}\nRaised by primitive operation at Tlapm_lib__Fpfile.iter_file in file \"src/backend/fpfile.ml\", line 846, characters 21-44\nCalled from Tlapm_lib__Fpfile.print in file \"src/backend/fpfile.ml\", line 875, characters 7-37\n{frame}"
        );
        return argument_failure(io, before, &error);
    }
    Ok(0)
}

pub(super) fn erase_fingerprints(
    io: &Io<'_>,
    path: &str,
    backend: &str,
    before: &[(String, Vec<String>)],
) -> Run<i32> {
    let is_directory = io.get_kind(path) == FileKind::Directory;
    let file = PathBuf::from(path);
    let read = io.call(move |s| s.read(&file));
    let open_error = if read.is_none() && !is_directory {
        let file = PathBuf::from(path);
        let reason = io
            .call(move |s| s.host().open_failure(&file, false))
            .ok_or_else(|| Decline(format!("a fingerprints file tlapm can't read: {path}")))?;
        Some(format!(
            "Sys_error({})\nRaised by primitive operation at Stdlib.open_in_gen in file \"stdlib.ml\", line 405, characters 28-54\nCalled from Stdlib.open_in_bin in file \"stdlib.ml\" (inlined), line 413, characters 2-47",
            quote_ocaml(&format!("{path}: {reason}"))
        ))
    } else {
        None
    };
    let bytes = read.unwrap_or_default();
    if is_newer_format(&bytes) {
        let toolbox = before
            .iter()
            .any(|(name, _)| matches!(name.as_str(), "--toolbox" | "--line" | "--toolbox-vsn"));
        report_newer_format(io, toolbox);
        io.err("tlapm: Exiting because of the above error.\n".into());
        return Ok(0);
    }
    let exception = if open_error.is_some() {
        open_error.as_deref()
    } else if is_directory {
        Some("Sys_error(\"Is a directory\")")
    } else {
        load_error(&bytes).map(|(error, _)| error)
    };
    if let Some(exception) = exception {
        let (origin, line) = match exception {
            _ if open_error.is_some() => ("Called from", "563, characters 13-29"),
            "fingerprint file with an older magic number" => ("Raised at", "566, characters 8-37"),
            "corrupted fingerprint file" => ("Raised at", "567, characters 34-56"),
            _ if input_error(&bytes).is_some() => {
                ("Raised by primitive operation at", "564, characters 16-39")
            }
            _ => ("Raised by primitive operation at", "568, characters 12-35"),
        };
        let site = match backend {
            "zenon" => "107, characters 5-39",
            "isabelle" => "110, characters 5-39",
            _ => "111, characters 16-62",
        };
        let frames = format!(
            "{exception}\n{origin} Tlapm_lib__Fpfile.load_fingerprints_aux in file \"src/backend/fpfile.ml\", line {line}\nCalled from Tlapm_lib__Fpfile.erase_results in file \"src/backend/fpfile.ml\", line 890, characters 2-28\nCalled from Tlapm_lib__Tlapm_args.erase_fp in file \"src/tlapm_args.ml\", line {site}\nCalled from Stdlib__Arg.parse_and_expand_argv_dynamic_aux.treat_action in file \"arg.ml\", line 194, characters 12-17\nCalled from Stdlib__List.iter in file \"list.ml\", line 114, characters 12-15\nCalled from Stdlib__Arg.parse_and_expand_argv_dynamic_aux in file \"arg.ml\", line 266, characters 8-27\nCalled from Tlapm_lib__Tlapm_args.parse_args in file \"src/tlapm_args.ml\", lines 64-65, characters 4-68\nCalled from Tlapm_lib__Tlapm_args.init in file \"src/tlapm_args.ml\", line 267, characters 2-67\nCalled from Tlapm_lib.init in file \"src/tlapm_lib.ml\", line 659, characters 13-59\n"
        );
        return argument_failure(io, before, &frames);
    }
    let versions = before
        .iter()
        .any(|(name, _)| name == "--safefp")
        .then(|| super::config::fingerprint_versions(io))
        .transpose()?;
    let cleaned = match versions.as_ref() {
        None => tla_next_prover::tlapm_cache::erase_results(&bytes, backend),
        Some((zenon, isabelle)) => tla_next_prover::tlapm_cache::erase_filtered_results(
            &bytes,
            backend,
            Some((zenon, isabelle)),
        ),
    }
    .ok_or_else(|| {
        Decline(format!(
            "the fingerprints tlapm rewrites when erasing {backend} from {path}"
        ))
    })?;
    let now = io.call(|s| get_local_time(s.host()));
    save_history(io, path, &[], now);
    let tmp = format!("{path}.tmp");
    write_file(io, &tmp, cleaned)?;
    rename(io, &tmp, path)?;
    io.out(format!(
        "(* fingerprints written in {} *)\n",
        quote_ocaml(path)
    ));
    Ok(0)
}

pub(super) fn rename(io: &Io<'_>, from: &str, to: &str) -> Run<()> {
    let (from, target) = (PathBuf::from(from), PathBuf::from(to));
    if io.call(move |s| s.overlay.rename(&from, &target, s.output.host)) {
        Ok(())
    } else {
        Err(get_abnormal_ending(to))
    }
}

fn is_newer_format(bytes: &[u8]) -> bool {
    matches!(read_marshaled(bytes, 0), Ok((MarshalValue::Int(MAGIC), offset)) if
        matches!(read_marshaled(bytes, offset), Ok((MarshalValue::Block(version), _)) if version.tag > 0))
}

fn report_newer_format(io: &Io<'_>, toolbox: bool) {
    let message = "fingerprint file is from a newer version of tlapm\nAborting.";
    io.err(if toolbox {
        format_toolbox_message(&["type:warning".into(), format!("msg:{message}")])
    } else {
        format!("{message}\n")
    });
}

fn load_error(bytes: &[u8]) -> Option<(&'static str, &'static str)> {
    if let Some(exception) = input_error(bytes) {
        return Some((exception, "corrupted"));
    }
    let (magic, offset) = read_marshaled(bytes, 0).ok()?;
    match integer(&magic)? {
        OLD_MAGIC => Some(("fingerprint file with an older magic number", "old")),
        MAGIC => Some((input_error(bytes.get(offset..)?)?, "corrupted")),
        _ => Some(("corrupted fingerprint file", "corrupted")),
    }
}

fn previous_file(io: &Io<'_>, path: &str) -> Option<String> {
    let history = format!("{path}.history");
    io.call(move |s| {
        let now = get_milliseconds(s.host());
        let folders = s.overlay.list(Path::new(&history), now, s.host())?;
        let mut previous = Vec::new();
        for folder in folders.into_iter().filter(|f| !f.name.starts_with('.')) {
            let path = format!("{history}/{}", folder.name);
            if let Some(file) = s
                .overlay
                .list(Path::new(&path), now, s.host())
                .and_then(|files| files.into_iter().find(|f| f.name == "fingerprints"))
            {
                previous.push((file.modified, format!("{path}/fingerprints")));
            }
        }
        previous.sort_by(|(mtime, left), (other, right)| {
            other.total_cmp(mtime).then_with(|| left.cmp(right))
        });
        previous.into_iter().next().map(|(_, name)| name)
    })
}

pub(super) enum LoadedCache {
    Table(Option<MarshalValue>),
    Fatal,
}

pub(super) fn load_cache(
    io: &Io<'_>,
    table: &mut FingerprintTable,
    path: &str,
    safe: bool,
    version: &str,
    toolbox: bool,
) -> Run<LoadedCache> {
    let bytes = read_bytes(io, path)?;
    if is_newer_format(&bytes) {
        report_newer_format(io, toolbox);
        return Ok(LoadedCache::Fatal);
    }
    if let Ok(contents) = load_fingerprints(table, &bytes, safe, version) {
        return Ok(LoadedCache::Table((!safe).then_some(contents)));
    }
    let unknown = || Decline(format!("a fingerprints file tlapm moves aside: {path}"));
    let (exception, suffix) = load_error(&bytes).ok_or_else(unknown)?;
    let renamed = format!("{path}.{suffix}");
    rename(io, path, &renamed)?;
    let mut recovered = None;
    let recovery = if let Some(previous) = previous_file(io, path) {
        let bytes = read_bytes(io, &previous)?;
        if let Ok(contents) = load_fingerprints(table, &bytes, safe, version) {
            recovered = (!safe).then_some(contents);
            format!(
                "previous fingerprints file ({previous}) loaded (i.e., one with current magic number)"
            )
        } else if is_newer_format(&bytes) {
            report_newer_format(io, toolbox);
            "Cannot load older fingerprints file: Tlapm_lib__Errors.Fatal".to_owned()
        } else {
            let (exception, _) = load_error(&bytes).ok_or_else(unknown)?;
            format!("Cannot load older fingerprints file: {exception}")
        }
    } else {
        let history = format!("{path}.history");
        let kind = io.get_kind(&history);
        let reason = if matches!(kind, FileKind::File | FileKind::Other) {
            "Not a directory"
        } else {
            "No such file or directory"
        };
        let glob = format!("{history}/*/fingerprints");
        let system = io.call(|s| s.host().machine().system.clone());
        let error = match system.as_str() {
            "Linux" if glob.bytes().all(|byte| (b' '..127).contains(&byte)) => {
                format!(
                    "ls: cannot access '{}': {reason}\n",
                    glob.replace('\'', "'\\''")
                )
            }
            "Darwin" => format!("ls: {glob}: {reason}\n"),
            _ => return Err(unknown()),
        };
        io.err(error);
        "Cannot load older fingerprints file: Failure(\"`ls` returned no stdout when looking for older fingerprints file, so it appears that there are no older fingerprints files.\")".to_owned()
    };
    let message = format!(
        "Cannot load fingerprints file: {exception}, so moved fingerprints file by appending `.{suffix}` ({path} -> {renamed})\n{recovery}\n"
    );
    io.err(if toolbox {
        format_toolbox_message(&["type:warning".to_owned(), format!("msg:{message}")])
    } else {
        format!("{message}\n")
    });
    Ok(LoadedCache::Table(recovered))
}

const PROCESS_TRACE: &str = concat!(
    "Called from Tlapm_lib.main.f in file \"src/tlapm_lib.ml\", line 640, characters 23-43\n",
    "Called from Stdlib__List.fold_left in file \"list.ml\", line 125, characters 24-34\n",
    "Called from Tlapm_lib.main in file \"src/tlapm_lib.ml\", line 643, characters 13-40\n",
    "Called from Tlapm_lib.init in file \"src/tlapm_lib.ml\", line 659, characters 8-59\n",
);

pub(super) fn load_failure(io: &Io<'_>, parsed: &Parsed) -> Run<i32> {
    super::args::runtime_failure(
        io,
        parsed,
        &format!(
            "File \"src/backend/fpfile.ml\", line 652, characters 15-21: Assertion failed\nRaised at Tlapm_lib__Fpfile.load_fingerprints in file \"src/backend/fpfile.ml\", line 652, characters 15-27\nCalled from Tlapm_lib.process_module in file \"src/tlapm_lib.ml\", line 391, characters 16-55\n{PROCESS_TRACE}"
        ),
    )
}

pub(super) fn directory_write_failure(
    io: &Io<'_>,
    parsed: &Parsed,
    path: &str,
    theory: bool,
) -> Run<i32> {
    let reason = quote_ocaml(&format!("{path}: Is a directory"));
    let call = if theory {
        concat!(
            "Called from Stdlib.open_out in file \"stdlib.ml\" (inlined), line 336, characters 2-74\n",
            "Called from Tlapm_lib__Isabelle.thy_init in file \"src/backend/isabelle.ml\", line 634, characters 15-27\n",
            "Called from Tlapm_lib.process_obs in file \"src/tlapm_lib.ml\", line 230, characters 17-47\n"
        )
    } else {
        concat!(
            "Called from Stdlib.open_out_bin in file \"stdlib.ml\" (inlined), line 339, characters 2-76\n",
            "Called from Tlapm_lib__Fpfile.fp_init in file \"src/backend/fpfile.ml\", line 188, characters 11-31\n",
            "Called from Tlapm_lib.process_obs in file \"src/tlapm_lib.ml\", line 229, characters 16-48\n"
        )
    };
    argument_failure(
        io,
        &parsed.options,
        &format!(
            "Sys_error({reason})\nRaised by primitive operation at Stdlib.open_out_gen in file \"stdlib.ml\", line 331, characters 29-55\n{call}{}",
            super::MODULE_BACKTRACE
        ),
    )
}

pub(super) fn make_cache_directory(
    io: &Io<'_>,
    parsed: &Parsed,
    cache: &str,
    directory: &str,
) -> Run<Option<i32>> {
    for path in [cache, directory] {
        if io.exists(path) {
            continue;
        }
        let target = PathBuf::from(path);
        if io.call(move |s| s.overlay.create_directory(&target, false, s.output.host)) {
            continue;
        }
        let blocked = Path::new(path).ancestors().skip(1).any(|a| {
            matches!(
                io.get_kind(&a.to_string_lossy()),
                FileKind::File | FileKind::Other
            )
        });
        let code = if blocked { "ENOTDIR" } else { "ENOENT" };
        let exception = format!(
            "Unix.Unix_error(Unix.{code}, \"mkdir\", {})",
            quote_ocaml(path)
        );
        if path == cache {
            let message = format!(
                "Could not create the cache directory at the path `{cache}`. Please ensure that if a path is given via the command-line parameter `--cache-dir`, or via the variable `TLAPM_CACHE_DIR` of the runtime environment, that a directory at that path can be created. \nThe error message from calling `Unix.mkdir` is:\n{exception}"
            );
            io.err(if parsed.has("--toolbox") || parsed.has("--line") {
                format_toolbox_message(&["type:warning".to_owned(), format!("msg:{message}")])
            } else {
                format!("{message}\n")
            });
        } else {
            let error = format!(
                "{exception}\nRaised by primitive operation at Tlapm_lib.mkdir_tlaps in file \"src/tlapm_lib.ml\", line 88, characters 43-68\nCalled from Tlapm_lib.process_module in file \"src/tlapm_lib.ml\", line 290, characters 28-41\n{PROCESS_TRACE}"
            );
            return argument_failure(io, &parsed.options, &error).map(Some);
        }
    }
    Ok(None)
}
