use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Backends {
    Unchecked,
    Zenon,
    MissingIsabelle,
    All,
}

const ZENON: &str = r#"zenon -p0 -x tla -oisar -max-time 1d "$file""#;
const Z3: &str = r#"z3 -smt2 -v:0 AUTO_CONFIG=false smt.MBQI=true "$file""#;

pub(super) fn configuration(
    io: &Io<'_>,
    options: &[(String, Vec<String>)],
    backends: Backends,
) -> Run<String> {
    let installation = tlapm_installation(io)?;
    let installed = installation.is_some();
    let (executable, library) = installation.unwrap_or_else(|| ("tlapm".into(), None));
    let threads = options
        .iter()
        .rev()
        .find(|(name, _)| name == "--threads")
        .and_then(|(_, values)| parse_int(&values[0]))
        .unwrap_or_else(|| io.call(|session| session.host().online_processors()) as i64);
    let mut directories = include_directories(options, library.as_deref());
    directories.extend(library.iter().cloned());
    let search = if directories.is_empty() {
        "<< >>".into()
    } else {
        format!("<< \"{}\" >>", directories.join("\"\n                , \""))
    };
    let library = library
        .as_deref()
        .map(quote_ocaml)
        .unwrap_or_else(|| "N/A".into());
    let mut lines = vec![
        format!("version == \"{TLAPM_VERSION}\""),
        "built_with == \"OCaml 5.5.2\"".into(),
        format!("tlapm_executable == \"{executable}\""),
        format!("max_threads == {threads}"),
        format!("library_path == {library}"),
        format!("search_path == {search}"),
    ];
    if backends != Backends::Unchecked {
        backend_lines(io, options, &executable, installed, backends, &mut lines)?;
    }
    for (field, disable, variable) in [
        ("flatten_obligations", "--noflatten", "TLAPM_FLATTEN"),
        ("normalize", "--nonormal", "TLAPM_NORMALIZE"),
    ] {
        let enabled = args::setting_enabled(io, options, disable, variable);
        lines.push(format!(
            "{field} == {}",
            if enabled { "TRUE" } else { "FALSE" }
        ));
    }
    Ok(lines.join("\n"))
}

#[cfg(unix)]
pub(super) fn executable_on_path(io: &Io<'_>, path: &str, exe: &str) -> Run<Option<PathBuf>> {
    for directory in path.split(':') {
        let candidate = Path::new(if directory.is_empty() { "." } else { directory }).join(exe);
        if io.get_kind(&candidate.to_string_lossy()) == FileKind::File {
            if !io.call(|session| session.host().has_direct_file_access()) {
                return decline("the executable permissions on this tlapm host");
            }
            if tla_next_prover::spass::can_execute(&candidate) {
                return Ok(Some(candidate));
            }
        }
        if Path::new(exe).is_absolute() {
            break;
        }
    }
    Ok(None)
}

#[cfg(not(unix))]
pub(super) fn executable_on_path(_io: &Io<'_>, _path: &str, _exe: &str) -> Run<Option<PathBuf>> {
    decline("the Unix executables in tlapm's configuration")
}

pub(super) fn backend_paths(io: &Io<'_>, executable: &str) -> Run<(String, String)> {
    if io.platform() != Platform::Unix {
        return decline("tlapm's Unix backend configuration");
    }
    let prefix = get_dirname(&get_dirname(executable));
    let backend = format!("{prefix}/lib/tlapm/backends");
    let path = io
        .call(|session| session.host().get_variable("PATH"))
        .unwrap_or_default();
    let path = format!("{backend}/bin:{path}");
    if path.contains('\'') {
        return decline("tlapm's shell command for a search path containing a quote");
    }
    Ok((backend, path))
}

fn program_version(
    io: &Io<'_>,
    program: &Path,
    path: &str,
    name: &str,
    argument: &str,
) -> Run<String> {
    let output = std::process::Command::new(program)
        .arg(argument)
        .env("PATH", path)
        .output()
        .map_err(|_| Decline(format!("the version reported by {name}")))?;
    io.err(
        String::from_utf8(output.stderr)
            .map_err(|_| Decline(format!("{name}'s version diagnostic")))?,
    );
    String::from_utf8(output.stdout).map_err(|_| Decline(format!("{name}'s version string")))
}

fn isabelle_identifier(io: &Io<'_>, directory: &str) -> Run<String> {
    let file = PathBuf::from(format!("{directory}/etc/ISABELLE_IDENTIFIER"));
    io.call(move |session| session.host().read_text(&file))
        .ok_or_else(|| Decline("Isabelle's version identifier".into()))
}

fn zenon_fingerprint(version: &str) -> Option<String> {
    let mut fields = version
        .lines()
        .next()?
        .strip_prefix("zenon version ")?
        .split(' ');
    let numeric = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let release = fields.next()?.split('.').collect::<Vec<_>>();
    if release.len() != 3 || !release.into_iter().all(numeric) {
        return None;
    }
    let build = fields
        .next()?
        .strip_prefix('[')?
        .strip_suffix(']')?
        .get(1..)?;
    let date = fields.next()?.split('-').collect::<Vec<_>>();
    let [year, month, day] = date.as_slice() else {
        return None;
    };
    if !numeric(build)
        || year.len() != 4
        || month.len() != 2
        || day.len() != 2
        || !date.iter().all(|part| numeric(part))
    {
        return None;
    }
    Some(format!("Zenon version [{}]", build.parse::<i64>().ok()?))
}

pub(super) fn fingerprint_versions(io: &Io<'_>) -> Run<(String, String)> {
    let installation = tlapm_installation(io)?;
    let executable = installation
        .as_ref()
        .map_or("tlapm", |(exe, _)| exe.as_str());
    let (backend, path) = backend_paths(io, executable)?;
    let zenon = match executable_on_path(io, &path, "zenon")? {
        Some(program) => program_version(io, &program, &path, "zenon", "-v")?,
        None if installation.is_none() => "zenon version 0.8.4 [a268] 2017-11-14".to_owned(),
        None => return decline("the installed Zenon version for safe fingerprint erasure"),
    };
    let zenon = zenon_fingerprint(&zenon).ok_or_else(|| {
        Decline("the installed Zenon version for safe fingerprint erasure".into())
    })?;
    let directory = format!("{backend}/Isabelle-install");
    let poly = format!("{directory}/poly/poly");
    let isabelle = if executable_on_path(io, &path, &poly)?.is_some() {
        isabelle_identifier(io, &directory)?
            .lines()
            .next()
            .and_then(|line| line.split(':').next())
            .unwrap_or("(unknown)")
            .to_owned()
    } else if installation.is_none() {
        "Isabelle2025".to_owned()
    } else {
        io.err(format!("Executable {} not found.\n", quote_ocaml(&poly)));
        "(unknown)".to_owned()
    };
    Ok((zenon, isabelle))
}

pub(super) fn isabelle_heaps(isabelle: &str) -> String {
    ["Pure", "TLA+", "Options"]
        .map(|heap| quote_ocaml(&format!("{isabelle}/heaps/{heap}")))
        .join(", ")
}

fn isabelle_command(isabelle: &str, poly: &str) -> String {
    let heaps = isabelle_heaps(isabelle);
    format!(
        r#"export ISABELLE_HOME='{isabelle}'; export ML_HOME='{isabelle}/poly'; '{poly}' --eval 'PolyML.SaveState.loadHierarchy [{heaps}]' --eval "(use_thy $file_ml; writeln \"((TLAPS SUCCESS))\")" </dev/null"#
    )
}

pub(super) fn recheck_command(io: &Io<'_>, theory: &str) -> Run<String> {
    let executable = tlapm_installation(io)?.map_or_else(|| "tlapm".to_owned(), |(exe, _)| exe);
    let (backend, path) = backend_paths(io, &executable)?;
    let directory = format!("{backend}/Isabelle-install");
    let program = format!("{directory}/poly/poly");
    if !theory.is_ascii()
        || theory.bytes().any(|b| b < b' ' || b == 127)
        || directory.contains('\'')
    {
        return decline("tlapm's quoted Isabelle recheck command");
    }
    let quote = |s: &str| format!("'{}'", s.replace('\'', "'\\''"));
    Ok(format!(
        "file={}; file_ml={}; PATH='{path}'; {}",
        quote(theory),
        quote(&quote_ocaml(theory)),
        isabelle_command(&directory, &program)
    ))
}

fn backend_lines(
    io: &Io<'_>,
    options: &[(String, Vec<String>)],
    executable: &str,
    installed: bool,
    backends: Backends,
    lines: &mut Vec<String>,
) -> Run<()> {
    let (backend, path) = backend_paths(io, executable)?;
    let isabelle = format!("{backend}/Isabelle-install");
    let poly = format!("{isabelle}/poly/poly");
    let isabelle_cmd = isabelle_command(&isabelle, &poly);
    let solver = options
        .iter()
        .rev()
        .find(|(name, _)| name == "--solver")
        .map(|(_, values)| values[0].clone())
        .or_else(|| io.call(|session| session.host().get_variable("TLAPM_SMT_SOLVER")));
    for (name, exe, command, version_arg) in [
        ("Isabelle", poly.as_str(), isabelle_cmd.as_str(), ""),
        ("zenon", "zenon", ZENON, "-v"),
        ("CVC4", "cvc4", r#"cvc4 --lang=smt2 "$file""#, "--version"),
        ("Yices", "yices", r#"yices -tc "$file""#, "--version"),
        ("Z3", "z3", Z3, "-version"),
        (
            "VeriT",
            "veriT",
            r#"veriT --input=smtlib2 --disable-ackermann --disable-banner --disable-print-success "$file""#,
            "",
        ),
        ("SMT", "z3", Z3, "-version"),
        (
            "Spass",
            "SPASS",
            r#"SPASS -Auto -TPTP -PGiven=0 -PProblem=0 -PStatistic=0 "$file""#,
            "",
        ),
        (
            "Zipperposition",
            "zipperposition",
            r#"zipperposition "$file""#,
            "--version",
        ),
        ("LS4", "ls4", "ptl_to_trp -i $file | ls4", ""),
    ] {
        if backends == Backends::MissingIsabelle && name == "Isabelle" {
            lines.push(format!("Executable {} not found.", quote_ocaml(exe)));
            continue;
        }
        if matches!(backends, Backends::Zenon | Backends::MissingIsabelle) && name != "zenon" {
            continue;
        }
        if name == "SMT"
            && let Some(command) = &solver
        {
            lines.push(format!("SMT == {}", quote_ocaml(command)));
            continue;
        }
        let command = format!("PATH='{path}'; {command}");
        let Some(program) = executable_on_path(io, &path, exe)? else {
            if matches!(backends, Backends::Zenon | Backends::MissingIsabelle) {
                if installed {
                    return decline("the startup failure of a tlapm installation without Zenon");
                }
                // The native prover implements the Zenon release bundled with TLAPS.
                lines.push(format!("zenon == {}", quote_ocaml(&command)));
                lines.push("zenon version == \"zenon version 0.8.4 [a268] 2017-11-14\"".into());
                continue;
            }
            let missing = if Path::new(exe).is_absolute() {
                format!("Executable {} not found.", quote_ocaml(exe))
            } else {
                format!(
                    "Executable {} not found in this PATH:\n{path}\n",
                    quote_ocaml(exe)
                )
            };
            io.err(missing.clone());
            lines.push(missing);
            continue;
        };
        lines.push(format!("{name} == {}", quote_ocaml(&command)));
        let version = if name == "Isabelle" {
            isabelle_identifier(io, &isabelle)?
        } else if version_arg.is_empty() {
            "unknown".into()
        } else {
            program_version(io, &program, &path, name, version_arg)?
        };
        if let Some(first) = version.split_terminator('\n').next() {
            lines.push(format!("{name} version == {}", quote_ocaml(first)));
        }
    }
    Ok(())
}

pub(super) fn missing_recheck_backend(io: &Io<'_>, parsed: &Parsed) -> Run<Option<i32>> {
    let Some((executable, _)) = tlapm_installation(io)? else {
        return Ok(None);
    };
    let (backend, path) = backend_paths(io, &executable)?;
    let poly = format!("{backend}/Isabelle-install/poly/poly");
    if executable_on_path(io, &path, &poly)?.is_some() {
        return Ok(None);
    }
    if io.get_kind(&poly) != FileKind::Absent {
        return decline("the shell diagnostic for an unusable Isabelle Poly/ML executable");
    }
    let message = format!("Executable {} not found.", quote_ocaml(&poly));
    if !(parsed.has("--verbose") || parsed.has("-v")) {
        io.err(message.clone());
    }
    let error = format!(
        "Failure({})\n{}",
        quote_ocaml(&message),
        concat!(
            "Raised at Stdlib.failwith in file \"stdlib.ml\", line 29, characters 17-33\n",
            "Called from Tlapm_lib__Params.solve_cmd in file \"src/params.ml\", line 509, characters 25-60\n",
            "Called from Tlapm_lib__Isabelle.recheck in file \"src/backend/isabelle.ml\", line 750, characters 15-55\n",
            "Called from Tlapm_lib__Ext.Std.finally in file \"src/util/ext.ml\", line 129, characters 16-20\n",
            "Re-raised at Tlapm_lib__Ext.Std.finally in file \"src/util/ext.ml\", line 134, characters 8-16\n",
            "Called from Tlapm_lib.process_module in file \"src/tlapm_lib.ml\", line 526, characters 16-79\n",
            "Called from Tlapm_lib.main.f in file \"src/tlapm_lib.ml\", line 640, characters 23-43\n",
            "Called from Stdlib__List.fold_left in file \"list.ml\", line 125, characters 24-34\n",
            "Called from Tlapm_lib.main in file \"src/tlapm_lib.ml\", line 643, characters 13-40\n",
            "Called from Tlapm_lib.init in file \"src/tlapm_lib.ml\", line 659, characters 8-59\n"
        )
    );
    args::failure(io, &parsed.options, &error, Backends::MissingIsabelle).map(Some)
}
