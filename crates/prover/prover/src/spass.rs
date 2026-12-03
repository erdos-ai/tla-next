//! SPASS as tlapm runs it (`Params.spass_tptp`): `SPASS -Auto -TPTP -PGiven=0 -PProblem=0
//! -PStatistic=0 "$file"` on the PATH, with its stdout in a file Prep.gen_smt_solve reads for the
//! verdict and its stderr on tlapm's stdout.

mod tptp;

use prove_decide::{DecideError, Decision, Limits, Statistic, Verdict};

/// The statistic that holds what SPASS writes on stderr, which tlapm copies to its stdout.
pub const STDERR: &str = "stderr";

#[derive(Clone)]
pub struct Executable {
    #[cfg(unix)]
    program: std::path::PathBuf,
    #[cfg(unix)]
    search_path: std::ffi::OsString,
}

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
pub fn can_execute(path: &std::path::Path) -> bool {
    use std::ffi::{CString, c_char, c_int};
    use std::os::unix::ffi::OsStrExt;
    unsafe extern "C" {
        fn access(path: *const c_char, mode: c_int) -> c_int;
    }
    const X_OK: c_int = 1;
    CString::new(path.as_os_str().as_bytes()).is_ok_and(|path| {
        // SAFETY: path is NUL-terminated and access reads it only during this call.
        unsafe { access(path.as_ptr(), X_OK) == 0 }
    })
}

#[cfg(unix)]
fn find_on_path(path: &std::ffi::OsStr, name: &str) -> Option<std::path::PathBuf> {
    std::env::split_paths(path)
        .map(|directory| {
            if directory.as_os_str().is_empty() {
                std::path::PathBuf::from(".").join(name)
            } else {
                directory.join(name)
            }
        })
        .find(|candidate| candidate.is_file() && can_execute(candidate))
}

#[cfg(unix)]
pub fn locate() -> Result<Executable, DecideError> {
    let path =
        std::env::var_os("PATH").ok_or_else(|| DecideError::Declined("an unset PATH".into()))?;
    let exe = find_on_path(&path, "tlapm")
        .and_then(|exe| exe.canonicalize().ok())
        .or_else(|| std::env::current_exe().ok())
        .ok_or_else(|| DecideError::Declined("the tlapm executable's directory".into()))?;
    let prefix = exe
        .parent()
        .and_then(std::path::Path::parent)
        .ok_or_else(|| DecideError::Declined("the tlapm installation prefix".into()))?;
    let mut search = prefix.join("lib/tlapm/backends/bin").into_os_string();
    search.push(":");
    search.push(path);
    if let Some(program) = find_on_path(&search, "SPASS") {
        return Ok(Executable {
            program,
            search_path: search,
        });
    }
    let path = search
        .to_str()
        .ok_or_else(|| DecideError::Declined("a PATH that isn't UTF-8".into()))?;
    Err(DecideError::Prover(format!(
        "Executable \"SPASS\" not found in this PATH:\n{path}\n"
    )))
}

pub fn decide(text: &str, limits: &Limits) -> Result<Decision, DecideError> {
    match locate() {
        Ok(path) => decide_with(&path, text, limits),
        Err(_) if tptp::proves(text, limits) => Ok(Decision {
            verdict: Verdict::Unsat,
            statistics: vec![(STDERR, Statistic::Text(String::new()))],
        }),
        Err(error) => Err(error),
    }
}

#[cfg(unix)]
pub fn decide_with(
    spass: &Executable,
    text: &str,
    limits: &Limits,
) -> Result<Decision, DecideError> {
    let file = write_new_file(text)?;
    let output = run(spass, &file, limits);
    let _ = std::fs::remove_file(&file);
    let (stdout, stderr) = output?;
    let stderr = String::from_utf8(stderr)
        .map_err(|_| DecideError::Declined("what SPASS writes that isn't UTF-8".into()))?;
    let mut statistics = vec![(STDERR, Statistic::Text(stderr))];
    let verdict = if is_unsat(&String::from_utf8_lossy(&stdout)) {
        Verdict::Unsat
    } else if stdout.starts_with(b"sat") || stdout.starts_with(b"unknown") {
        let output = String::from_utf8(stdout)
            .map_err(|_| DecideError::Declined("a SPASS status that isn't UTF-8".into()))?;
        let sat = output.split_whitespace().next() == Some("sat");
        statistics.push(("output", Statistic::Text(output)));
        if sat { Verdict::Sat } else { Verdict::Unknown }
    } else {
        Verdict::Unknown
    };
    Ok(Decision {
        verdict,
        statistics,
    })
}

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
            "tla-next-spass-{}-{}.tptp",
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
    spass: &Executable,
    file: &std::path::Path,
    limits: &Limits,
) -> Result<(Vec<u8>, Vec<u8>), DecideError> {
    use std::io::Read;
    use std::process::{Command, Stdio};
    use std::thread::JoinHandle;
    let declined = |error: std::io::Error| DecideError::Declined(format!("SPASS: {error}"));
    let mut child = Command::new(&spass.program)
        .env("PATH", &spass.search_path)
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
pub fn locate() -> Result<Executable, DecideError> {
    Err(DecideError::Declined(
        "SPASS, which tlapm runs only on Unix".into(),
    ))
}

#[cfg(not(unix))]
pub fn decide_with(
    _spass: &Executable,
    _text: &str,
    _limits: &Limits,
) -> Result<Decision, DecideError> {
    Err(DecideError::Declined(
        "SPASS, which tlapm runs only on Unix".into(),
    ))
}
