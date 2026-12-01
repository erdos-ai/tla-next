//! SPASS as tlapm runs it (`Params.spass_tptp`): `SPASS -Auto -TPTP -PGiven=0 -PProblem=0
//! -PStatistic=0 "$file"` on the PATH, with its stdout in a file Prep.gen_smt_solve reads for the
//! verdict and its stderr on tlapm's stdout. Prove It has no port of SPASS: it runs the one
//! installed, and declines where there is none, since tlapm's report of that names its PATH.

use prove_decide::{DecideError, Decision, Limits};

/// The statistic that holds what SPASS writes on stderr, which tlapm copies to its stdout.
pub const STDERR: &str = "stderr";

/// Prep.spass_unsat_re, Prep.eprover_unsat_re and Prep.generic_unsat_re: what gen_smt_solve reads
/// as a proof in any back end's stdout.
#[cfg(unix)]
fn is_unsat(stdout: &str) -> bool {
    stdout.contains("SPASS beiseite: Proof found")
        || stdout.contains("SZS status Theorem")
        || stdout.starts_with("unsat")
        || stdout.contains("\nunsat")
}

#[cfg(unix)]
fn find_on_path(name: &str) -> Option<std::path::PathBuf> {
    use std::os::unix::fs::PermissionsExt;
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path)
        .map(|directory| {
            if directory.as_os_str().is_empty() {
                std::path::PathBuf::from(".").join(name)
            } else {
                directory.join(name)
            }
        })
        .find(|candidate| {
            std::fs::metadata(candidate)
                .is_ok_and(|meta| meta.is_file() && meta.permissions().mode() & 0o111 != 0)
        })
}

/// SPASS's verdict on the file tlapm writes it. A canceled decision kills SPASS and declines.
#[cfg(unix)]
pub fn decide(text: &str, limits: &Limits) -> Result<Decision, DecideError> {
    use prove_decide::{Statistic, Verdict};
    let Some(spass) = find_on_path("SPASS") else {
        return Err(DecideError::Declined(
            "SPASS, which isn't on the PATH, where tlapm's report names its PATH".into(),
        ));
    };
    let file = write_new_file(text)?;
    let output = run(&spass, &file, limits);
    let _ = std::fs::remove_file(&file);
    let (stdout, stderr) = output?;
    let stdout = String::from_utf8_lossy(&stdout);
    // Where SPASS's stdout starts with `sat` or `unknown`, tlapm's toolbox message holds it.
    if !is_unsat(&stdout) && (stdout.starts_with("sat") || stdout.starts_with("unknown")) {
        return Err(DecideError::Declined(
            "SPASS's status, which tlapm prints where it starts with sat or unknown".into(),
        ));
    }
    let stderr = String::from_utf8(stderr)
        .map_err(|_| DecideError::Declined("what SPASS writes that isn't UTF-8".into()))?;
    Ok(Decision {
        verdict: if is_unsat(&stdout) {
            Verdict::Unsat
        } else {
            Verdict::Unknown
        },
        statistics: vec![(STDERR, Statistic::Text(stderr))],
    })
}

// A new file of the temporary directory's that holds `text`, which no one else can read or have
// made beforehand, as a link to another file.
#[cfg(unix)]
fn write_new_file(text: &str) -> Result<std::path::PathBuf, DecideError> {
    use std::io::{ErrorKind, Write};
    use std::os::unix::fs::OpenOptionsExt;
    use std::sync::atomic::{AtomicU64, Ordering};
    static COUNT: AtomicU64 = AtomicU64::new(0);
    let declined =
        |error: std::io::Error| DecideError::Declined(format!("a file for SPASS: {error}"));
    loop {
        let path = std::env::temp_dir().join(format!(
            "prove-it-spass-{}-{}.tptp",
            std::process::id(),
            COUNT.fetch_add(1, Ordering::Relaxed)
        ));
        match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&path)
        {
            Ok(mut file) => {
                if let Err(error) = file.write_all(text.as_bytes()) {
                    let _ = std::fs::remove_file(&path);
                    return Err(declined(error));
                }
                return Ok(path);
            }
            Err(error) if error.kind() == ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(declined(error)),
        }
    }
}

// SPASS's stdout and stderr, each read on a thread of its own so that neither pipe fills, until
// SPASS exits or the decision is canceled.
#[cfg(unix)]
fn run(
    spass: &std::path::Path,
    file: &std::path::Path,
    limits: &Limits,
) -> Result<(Vec<u8>, Vec<u8>), DecideError> {
    use std::io::Read;
    use std::process::{Command, Stdio};
    use std::thread::JoinHandle;
    let declined = |error: std::io::Error| DecideError::Declined(format!("SPASS: {error}"));
    let mut child = Command::new(spass)
        .args([
            "-Auto",
            "-TPTP",
            "-PGiven=0",
            "-PProblem=0",
            "-PStatistic=0",
        ])
        .arg(file)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(declined)?;
    fn read(pipe: Option<impl Read + Send + 'static>) -> JoinHandle<Vec<u8>> {
        std::thread::spawn(move || {
            let mut bytes = Vec::new();
            if let Some(mut pipe) = pipe {
                let _ = pipe.read_to_end(&mut bytes);
            }
            bytes
        })
    }
    let stdout = read(child.stdout.take());
    let stderr = read(child.stderr.take());
    while child.try_wait().map_err(declined)?.is_none() {
        if limits.is_canceled() {
            let _ = child.kill();
            let _ = child.wait();
            return Err(DecideError::Declined("SPASS, canceled".into()));
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    let join = |handle: JoinHandle<Vec<u8>>| {
        handle
            .join()
            .map_err(|_| DecideError::Declined("what SPASS writes".into()))
    };
    Ok((join(stdout)?, join(stderr)?))
}

#[cfg(not(unix))]
pub fn decide(_text: &str, _limits: &Limits) -> Result<Decision, DecideError> {
    Err(DecideError::Declined(
        "SPASS, which tlapm runs only on Unix".into(),
    ))
}
