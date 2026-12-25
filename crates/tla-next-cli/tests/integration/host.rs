//! What the run's machine changes, against what TLC printed or left there at d8fb231: a spec's text
//! that isn't UTF-8, the time zone, the files of a run that declines, and a standard output that
//! doesn't block.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const COUNTER: &str = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 2\n====\n";

fn directory(name: &str, files: &[(&str, &[u8])]) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("tla-next-host-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).expect("a directory");
    for (file, bytes) in files {
        std::fs::write(directory.join(file), bytes).expect("a file");
    }
    directory
}

fn command(directory: &Path, args: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_tla-next"));
    command.args(args).env("TZ", "UTC").current_dir(directory);
    command
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

fn assert_exits(output: &Output, code: i32) {
    assert_eq!(
        (output.status.code(), text(&output.stderr).as_str()),
        (Some(code), ""),
        "{}",
        text(&output.stdout)
    );
}

// TLC and SANY read a Latin-1 comment in the spec, a module it extends and the configuration.
#[test]
fn reads_files_that_are_not_utf_8() {
    let directory = directory(
        "latin-1",
        &[
            (
                "M.tla",
                b"---- MODULE M ----\nEXTENDS B\n\\* caf\xe9\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
            ),
            ("B.tla", b"---- MODULE B ----\n\\* \xff\xfe\n====\n"),
            ("M.cfg", b"\\* caf\xe9\nINIT Init\nNEXT Next\n"),
        ],
    );
    let checked = command(&directory, &["M"])
        .output()
        .expect("the binary runs");
    assert_exits(&checked, 0);
    assert!(text(&checked.stdout).contains("2 states generated, 1 distinct states found"));
    let parsed = command(&directory, &["tla2sany.SANY", "M.tla"])
        .output()
        .expect("the binary runs");
    assert_exits(&parsed, 0);
    assert!(text(&parsed.stdout).contains("Semantic processing of module M\n"));
    let exported = command(&directory, &["tla2sany.xml.XMLExporter", "-o", "M.tla"])
        .output()
        .expect("the binary runs");
    assert_exits(&exported, 0);
    assert!(text(&exported.stdout).contains("<filename>B</filename>"));
    std::fs::remove_dir_all(directory).expect("a removed directory");
}

// The JVM takes an empty TZ for unset, and Java names each zone in the date TLC ends the trace
// exploration spec with. On Windows the binary declines to write one.
#[cfg(unix)]
#[test]
fn dates_the_trace_exploration_spec_as_java_does() {
    let mut zones = vec![
        ("GMT", "Wed Nov 11 04:26:40 GMT 2026"),
        ("UTC -Duser.timezone=GMT", "Wed Nov 11 04:26:40 GMT 2026"),
        ("GMT -Duser.timezone=", "Wed Nov 11 04:26:40 GMT 2026"),
    ];
    if Path::new("/usr/share/zoneinfo/America/New_York").exists() {
        let date = "Tue Nov 10 23:26:40 EST 2026";
        zones.push(("America/New_York", date));
        zones.push((":posix/America/New_York", date));
        zones.push(("UTC -Duser.timezone=America/New_York", date));
    }
    if std::fs::canonicalize("/etc/localtime").is_ok_and(|link| link.ends_with("Etc/UTC")) {
        zones.push(("", "Wed Nov 11 04:26:40 UTC 2026"));
    }
    for (zone, date) in zones {
        let directory = directory(
            "zone",
            &[
                ("M.tla", COUNTER.as_bytes()),
                ("M.cfg", b"INIT Init\nNEXT Next\nINVARIANT Inv\n"),
            ],
        );
        let (zone, args) = match zone.split_once(' ') {
            Some((zone, option)) => (zone, vec![option, "tlc2.TLC", "M"]),
            None => (zone, vec!["M"]),
        };
        let output = command(&directory, &args)
            .env("TZ", zone)
            .env("TLA_NEXT_TEST_NOW", "1794371200000")
            .output()
            .expect("the binary runs");
        assert_exits(&output, 12);
        let spec = std::fs::read_to_string(directory.join("M_TTrace_1794371200.tla"))
            .expect("the trace exploration spec");
        assert!(
            spec.ends_with(&format!("\\* Generated on {date}")),
            "TZ={zone} {args:?}: {spec}"
        );
        if date.contains("EST") {
            assert!(text(&output.stdout).contains("(2026-11-10 23:26:4"));
        }
        std::fs::remove_dir_all(directory).expect("a removed directory");
    }
}

// The binary doesn't know the name Java gives this zone, so it declines, and leaves the directory
// as it found it.
#[test]
fn a_decline_puts_back_the_trace_files() {
    let directory = directory(
        "decline",
        &[
            ("M.tla", COUNTER.as_bytes()),
            ("M.cfg", b"INIT Init\nNEXT Next\nINVARIANT Inv\n"),
            ("trace.json", b"the user's own"),
        ],
    );
    let output = command(&directory, &["-dumpTrace", "json", "trace.json", "M"])
        .env("TZ", "Nowhere/Known")
        .output()
        .expect("the binary runs");
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        text(&output.stderr),
        "tla-next: not native yet: the date of the trace exploration spec in this time zone\n"
    );
    assert_eq!(
        std::fs::read(directory.join("trace.json")).expect("the user's file"),
        b"the user's own"
    );
    let mut names: Vec<_> = std::fs::read_dir(&directory)
        .expect("the directory")
        .map(|entry| entry.expect("an entry").file_name())
        .filter(|name| name != "states")
        .collect();
    names.sort();
    assert_eq!(names, ["M.cfg", "M.tla", "trace.json"]);
    std::fs::remove_dir_all(directory).expect("a removed directory");
}

#[cfg(unix)]
fn stop_blocking(descriptor: &impl std::os::fd::AsRawFd) {
    unsafe extern "C" {
        fn fcntl(descriptor: i32, command: i32, ...) -> i32;
    }
    const F_SETFL: i32 = 4;
    const O_NONBLOCK: i32 = if cfg!(target_os = "macos") { 4 } else { 0o4000 };
    // SAFETY: the descriptor is open, and F_SETFL takes an int.
    assert_eq!(
        unsafe { fcntl(descriptor.as_raw_fd(), F_SETFL, O_NONBLOCK) },
        0
    );
}

// An input that doesn't block has nothing yet, rather than nothing more.
#[cfg(unix)]
#[test]
fn waits_for_an_input_that_does_not_block() {
    use std::io::Write as _;

    let directory = directory("input", &[]);
    let (reader, mut writer) = std::io::pipe().expect("a pipe");
    stop_blocking(&reader);
    let child = command(&directory, &["-cp", "tla2tools.jar", "tlc2.REPL"])
        .env("TERM", "dumb")
        .stdin(Stdio::from(reader))
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("the binary runs");
    for line in ["1 + 1\n", "2 + 3\n"] {
        std::thread::sleep(std::time::Duration::from_millis(200));
        writer.write_all(line.as_bytes()).expect("a line");
    }
    drop(writer);
    let output = child.wait_with_output().expect("an exit");
    let printed = text(&output.stdout);
    assert!(
        printed.contains("2\n") && printed.contains("5\n"),
        "{printed}{}",
        text(&output.stderr)
    );
    std::fs::remove_dir_all(directory).expect("a removed directory");
}

// Another process that shares the pipe, as a Node parent does, can stop it from blocking.
#[cfg(unix)]
#[test]
fn prints_everything_to_a_pipe_that_does_not_block() {
    use std::io::Read as _;

    let directory = directory(
        "pipe",
        &[
            (
                "M.tla",
                b"---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 20000 /\\ x' = x + 1 /\\ PrintT(<<\"state\", x>>)\n====\n",
            ),
            ("M.cfg", b"INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"),
        ],
    );
    let (mut reader, writer) = std::io::pipe().expect("a pipe");
    stop_blocking(&writer);
    let mut child = command(&directory, &["-workers", "1", "M"])
        .stdout(Stdio::from(writer))
        .spawn()
        .expect("the binary runs");
    std::thread::sleep(std::time::Duration::from_millis(500));
    let mut printed = String::new();
    reader.read_to_string(&mut printed).expect("the output");
    assert_eq!(child.wait().expect("an exit").code(), Some(0));
    assert_eq!(printed.matches("<<\"state\", ").count(), 20_000);
    assert!(printed.contains("20001 states generated, 20001 distinct states found"));
    std::fs::remove_dir_all(directory).expect("a removed directory");
}
