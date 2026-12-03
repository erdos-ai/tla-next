use super::*;

fn message(io: &Io<'_>, toolbox: bool, text: &str) {
    io.err(if toolbox {
        format_toolbox_message(&["type:warning".into(), format!("msg:{text}")])
    } else {
        format!("{text}\n")
    });
}

#[cfg(unix)]
fn measured_log(io: &Io<'_>, name: &str, stem: &str, text: &str) -> Run<Vec<u8>> {
    use std::os::unix::fs::DirBuilderExt;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let unsupported = || Decline("the tlapm option -C".into());
    if !io.call(|s| s.host().has_direct_file_access())
        || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || text
            != encode_proof_theory(name, &[], &[], true).map_err(|e| get_obligation_error(&e))?
    {
        return Err(unsupported());
    }
    let Some((executable, _)) = tlapm_installation(io)? else {
        return Err(unsupported());
    };
    let (backend, search) = config::backend_paths(io, &executable)?;
    let directory = format!("{backend}/Isabelle-install");
    let poly = format!("{directory}/poly/poly");
    let heaps = config::isabelle_heaps(&directory);
    let staging = loop {
        let suffix = NEXT.fetch_add(1, Ordering::Relaxed);
        let staging =
            std::env::temp_dir().join(format!("tla-next-recheck-{}-{suffix}", std::process::id()));
        match std::fs::DirBuilder::new().mode(0o700).create(&staging) {
            Ok(()) => break staging,
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(_) => return Err(unsupported()),
        }
    };
    let run = || {
        std::fs::write(staging.join(format!("{name}.thy")), text)?;
        std::process::Command::new(poly)
            .env("PATH", search)
            .env("ISABELLE_HOME", &directory)
            .env("ML_HOME", format!("{directory}/poly"))
            .args([
                "--eval",
                &format!("PolyML.SaveState.loadHierarchy [{heaps}]"),
                "--eval",
                &format!(r#"(use_thy "{name}"; writeln "((TLAPS SUCCESS))")"#),
            ])
            .current_dir(&staging)
            .stdin(std::process::Stdio::null())
            .output()
    };
    let output = run();
    let _ = std::fs::remove_dir_all(&staging);
    let output = output.map_err(|_| unsupported())?;
    let stdout = String::from_utf8(output.stdout).map_err(|_| unsupported())?;
    if !output.status.success()
        || !output.stderr.is_empty()
        || !stdout.lines().any(|line| line == "*** TLAPS PARSED")
        || !stdout.lines().any(|line| line == "((TLAPS SUCCESS))")
    {
        return Err(unsupported());
    }
    let mut log = format!("% {}\n", config::recheck_command(io, stem)?);
    for line in stdout.split_inclusive('\n') {
        log.push_str(line);
        log.push('\n');
    }
    Ok(log.into_bytes())
}

#[cfg(not(unix))]
fn measured_log(_io: &Io<'_>, _name: &str, _stem: &str, _text: &str) -> Run<Vec<u8>> {
    decline("the tlapm option -C")
}

pub(super) fn run(
    io: &Io<'_>,
    module: &ModuleObligations,
    directory: &str,
    generated: bool,
    toolbox: bool,
    parsed: &Parsed,
) -> Run<Option<i32>> {
    message(
        io,
        toolbox,
        "Checking the proofs with Isabelle. This may take a long time.",
    );
    if let Some(status) = config::missing_recheck_backend(io, parsed)? {
        return Ok(Some(status));
    }
    let name = &module.name;
    let stem = format!("{directory}/{name}");
    let theory = format!("{stem}.thy");
    let log = format!("{directory}/isabelle.log");
    let path = PathBuf::from(&theory);
    let text = io.call(move |session| session.read(&path));
    let parsed = if let Some(bytes) = text {
        let text = std::str::from_utf8(&bytes)
            .map_err(|_| Decline("a non-UTF-8 Isabelle checking theory".into()))?;
        if !generated
            && text
                != encode_proof_theory(name, &[], &[], true)
                    .map_err(|e| get_obligation_error(&e))?
        {
            return decline("the trace of a preexisting Isabelle checking theory");
        }
        let limits = Limits::new(f64::INFINITY, None, None);
        match tla_next_prover::decide("isabelle", text, &limits) {
            Ok(result) if result.verdict == Verdict::Unsat => {}
            _ => {
                return decline(
                    "the diagnostic Isabelle prints while rechecking the generated theory",
                );
            }
        }
        if io.get_kind(&log) != FileKind::Directory {
            // The Isabelle interaction log records Poly/ML process and GC timings.
            write_file(io, &log, measured_log(io, name, &stem, text)?)?;
        }
        if text
            .lines()
            .any(|line| line.starts_with(r#"ML_command \<open> writeln "*** TLAPS ENTER "#))
        {
            return decline("the ordering of Isabelle's parallel obligation trace");
        }
        true
    } else {
        if generated || io.get_kind(&theory) != FileKind::Absent {
            return decline("an Isabelle recheck theory that cannot be read");
        }
        if io.get_kind(&log) != FileKind::Directory {
            if !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                return decline("the Isabelle theory name in the interaction log");
            }
            let cwd = io.call(|session| session.host().current_dir());
            let absolute = if theory.starts_with('/') {
                join_paths("", &theory)
            } else {
                join_paths(&cwd.to_string_lossy(), &theory)
            };
            if !absolute.is_ascii() || absolute.contains(['"', '\\', '\n', '\r']) {
                return decline("the path Isabelle prints for a missing theory");
            }
            let command = config::recheck_command(io, &stem)?;
            let contents = format!(
                "% {command}\nPoly/ML 5.9.1 Release\n\nval it = (): unit\n\n*** No such file: \"{absolute}\"\n\n*** The error(s) above occurred for theory \"Draft.{name}\"\n\nException- TOPLEVEL_ERROR raised\n\n"
            );
            write_file(io, &log, contents.into_bytes())?;
        }
        false
    };
    let trace = if parsed {
        " done *)\n(* Obligation checking trace follows. *)\n(* "
    } else {
        ""
    };
    io.out(format!(
        "(* Isabelle parsing {} ...{trace}*)\n",
        quote_ocaml(&theory)
    ));
    message(io, toolbox, "Proof checking done. No errors found.");
    if !parsed {
        io.err("Warning: Isabelle/TLA+ returned non-zero exit code\n".into());
    }
    Ok(None)
}
