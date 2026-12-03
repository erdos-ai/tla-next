use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use prove_decide::{DecideError, Decision, Limits, Statistic, Verdict};

/// The file `program` names in the PATH, as the shell's `type` finds it for `Params.get_exec`.
pub fn find_program(program: &str) -> Option<PathBuf> {
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path)
        .map(|directory| directory.join(format!("{program}{}", std::env::consts::EXE_SUFFIX)))
        .find(|candidate| is_program(candidate))
}

#[cfg(unix)]
fn is_program(candidate: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    fs::metadata(candidate)
        .is_ok_and(|metadata| metadata.is_file() && metadata.permissions().mode() & 0o111 != 0)
}

#[cfg(not(unix))]
fn is_program(candidate: &Path) -> bool {
    candidate.is_file()
}

fn get_stem() -> PathBuf {
    static COUNT: AtomicU64 = AtomicU64::new(0);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_nanos());
    std::env::temp_dir().join(format!(
        "prove-it-{}-{}-{nanos}",
        std::process::id(),
        COUNT.fetch_add(1, Ordering::Relaxed)
    ))
}

struct Files {
    input: PathBuf,
    output: PathBuf,
    errors: PathBuf,
}

impl Drop for Files {
    fn drop(&mut self) {
        for file in [&self.input, &self.output, &self.errors] {
            let _ = fs::remove_file(file);
        }
    }
}

fn fail(what: &str, error: &std::io::Error) -> DecideError {
    DecideError::Declined(format!("{what}: {error}"))
}

fn with_suffix(stem: &Path, suffix: &str) -> PathBuf {
    let mut name = stem.as_os_str().to_owned();
    name.push(suffix);
    PathBuf::from(name)
}

fn read(file: &Path) -> Result<String, DecideError> {
    fs::read(file)
        .map(|bytes| String::from_utf8_lossy(&bytes).into_owned())
        .map_err(|error| fail("a solver's output Prove It can't read", &error))
}

// Prep.gen_smt_solve's `finished`: `unsat` at the start of a line proves the obligation
// (`generic_unsat_re`), and anything else fails it.
fn get_verdict(output: &str) -> Verdict {
    if output.lines().any(|line| line.starts_with("unsat"))
        || output.contains("SPASS beiseite: Proof found")
        || output.contains("SZS status Theorem")
    {
        Verdict::Unsat
    } else if output.starts_with("sat") {
        Verdict::Sat
    } else {
        Verdict::Unknown
    }
}

/// Runs `program` on a file that holds `text`, with `arguments` before the file, until it ends,
/// the deadline passes (Schedule kills a back end at its time limit) or the decision is canceled.
pub fn run(
    program: &Path,
    arguments: &[&str],
    suffix: &str,
    text: &str,
    limits: &Limits,
) -> Result<Decision, DecideError> {
    let stem = get_stem();
    let files = Files {
        input: with_suffix(&stem, suffix),
        output: with_suffix(&stem, &format!("{suffix}.out")),
        errors: with_suffix(&stem, &format!("{suffix}.err")),
    };
    let cannot_write = |error| fail("a temporary file Prove It can't write", &error);
    fs::write(&files.input, text).map_err(cannot_write)?;
    let output = File::create(&files.output).map_err(cannot_write)?;
    let errors = File::create(&files.errors).map_err(cannot_write)?;
    let mut child = Command::new(program)
        .args(arguments)
        .arg(&files.input)
        .stdin(Stdio::null())
        .stdout(output)
        .stderr(errors)
        .spawn()
        .map_err(|error| fail("a solver Prove It can't start", &error))?;
    let mut pause = Duration::from_micros(200);
    let stop = loop {
        match child.try_wait() {
            Ok(Some(_)) => break "answered",
            Ok(None) => {}
            Err(error) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(fail("a solver Prove It can't wait for", &error));
            }
        }
        let stop = if limits.is_canceled() {
            Some("canceled")
        } else if limits.is_past_deadline() {
            Some("time limit")
        } else {
            None
        };
        if let Some(stop) = stop {
            let _ = child.kill();
            let _ = child.wait();
            break stop;
        }
        std::thread::sleep(pause);
        pause = (pause * 2).min(Duration::from_millis(10));
    };
    let output = read(&files.output)?;
    let errors = read(&files.errors)?;
    // tlapm reads nothing a back end it killed wrote.
    let verdict = if stop == "answered" {
        get_verdict(&output)
    } else {
        Verdict::Unknown
    };
    Ok(Decision {
        verdict,
        statistics: vec![
            ("stop", Statistic::Text(stop.to_owned())),
            ("output", Statistic::Text(output)),
            ("errors", Statistic::Text(errors)),
        ],
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unsat_at_the_start_of_a_line_proves() {
        assert_eq!(get_verdict("unsat\n"), Verdict::Unsat);
        assert_eq!(get_verdict("warning\nunsat\n"), Verdict::Unsat);
        assert_eq!(
            get_verdict("result: SPASS beiseite: Proof found"),
            Verdict::Unsat
        );
        assert_eq!(get_verdict("result: SZS status Theorem"), Verdict::Unsat);
        assert_eq!(get_verdict("sat\n"), Verdict::Sat);
        assert_eq!(get_verdict("unknown\n"), Verdict::Unknown);
        assert_eq!(get_verdict(" unsat\n"), Verdict::Unknown);
        assert_eq!(get_verdict(""), Verdict::Unknown);
        assert_eq!(get_verdict("(error \"no\")\n"), Verdict::Unknown);
    }
}
