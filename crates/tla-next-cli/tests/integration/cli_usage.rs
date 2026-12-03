//! Command-line errors recorded from TLC at d8fb231, before it reads a module.

use std::path::Path;
use std::process::Command;

#[test]
fn reports_configured_and_missing_inputs_as_tlc() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cli-usage");
    let mut names: Vec<_> = std::fs::read_dir(fixtures)
        .expect("fixtures")
        .map(|entry| entry.expect("a fixture").path())
        .collect();
    names.sort();
    assert!(!names.is_empty());
    for fixture in names {
        let args = std::fs::read_to_string(fixture.join("args")).expect("arguments");
        let expected = std::fs::read_to_string(fixture.join("tlc.out")).expect("TLC's output");
        for java_launch in [false, true] {
            let mut command = Command::new(env!("CARGO_BIN_EXE_tla-next"));
            if java_launch {
                command.arg("tlc2.TLC");
            }
            let output = command
                .args(args.lines())
                .current_dir(&fixture)
                .output()
                .expect("the binary runs");
            let actual = format!(
                "exit {}\n{}",
                output.status.code().unwrap_or(-1),
                String::from_utf8_lossy(&output.stdout)
                    .lines()
                    .filter(|line| !line.starts_with("TLC2 Version"))
                    .map(|line| format!("{line}\n"))
                    .collect::<String>()
            );
            assert_eq!(actual, expected, "{fixture:?}, Java launch: {java_launch}");
            assert!(output.stderr.is_empty(), "{:?}", output.stderr);
        }
    }
}

// TLC creates the file of a -userFile as it reads the option (`new FileWriter`), so the files of
// the ones before the argument it rejects are there, empty, and one after it isn't. Recorded from
// TLC at d8fb231.
#[test]
fn creates_the_user_files_tlc_read_before_it_stopped() {
    const USAGE: &str = "Usage: java tlc2.TLC [-help] [-option] inputfile\n";
    struct Case {
        args: &'static [&'static str],
        error: &'static str,
        made: &'static [&'static str],
        absent: &'static [&'static str],
    }
    let cases = [
        Case {
            args: &["-userFile", "u.txt", "-bogus", "Spec"],
            error: "Error: Error: unrecognized option: -bogus\n",
            made: &["u.txt"],
            absent: &[],
        },
        Case {
            args: &["-bogus", "-userFile", "u.txt"],
            error: "Error: Error: unrecognized option: -bogus\n",
            made: &[],
            absent: &["u.txt"],
        },
        Case {
            args: &[
                "-userFile",
                "u.txt",
                "-userFile",
                "v.txt",
                "-fp",
                "x",
                "Spec",
            ],
            error: "Error: Error: A number for -fp is required. But encountered x\n",
            made: &["u.txt", "v.txt"],
            absent: &[],
        },
        Case {
            args: &["-userFile", "u.txt", "-userFile"],
            error: "Error: Error: need to specify the full qualified file.\n",
            made: &["u.txt"],
            absent: &[],
        },
        Case {
            args: &["-userFile", "u.txt"],
            error: "Error: Error: Missing input TLA+ module.\n",
            made: &["u.txt"],
            absent: &[],
        },
    ];
    for (
        index,
        Case {
            args,
            error,
            made,
            absent,
        },
    ) in cases.into_iter().enumerate()
    {
        let directory = std::env::temp_dir().join(format!(
            "tla-next-cli-user-file-{}-{index}",
            std::process::id()
        ));
        std::fs::create_dir_all(&directory).expect("a directory");
        let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
            .arg("tlc2.TLC")
            .args(args)
            .current_dir(&directory)
            .output()
            .expect("the binary runs");
        let text: String = String::from_utf8_lossy(&output.stdout)
            .lines()
            .filter(|line| !line.starts_with("TLC2 Version"))
            .map(|line| format!("{line}\n"))
            .collect();
        assert_eq!(text, format!("{error}{USAGE}"), "{args:?}");
        assert_eq!(output.status.code(), Some(1), "{args:?}");
        assert!(output.stderr.is_empty(), "{:?}", output.stderr);
        for name in made {
            let written = std::fs::read(directory.join(name)).expect("the user file");
            assert!(written.is_empty(), "{args:?}");
        }
        for name in absent {
            assert!(!directory.join(name).exists(), "{args:?}");
        }
        std::fs::remove_dir_all(directory).expect("removed");
    }
}

#[test]
fn keeps_the_native_batch_launcher() {
    let directory = std::env::temp_dir().join(format!("tla-next-cli-batch-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    for name in ["One", "Two"] {
        std::fs::write(
            directory.join(format!("{name}.tla")),
            format!(
                "---- MODULE {name} ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n"
            ),
        )
        .expect("a module");
        std::fs::write(
            directory.join(format!("{name}.cfg")),
            "INIT Init\nNEXT Next\n",
        )
        .expect("a configuration");
    }
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["-workers", "1", "-fp", "0", "-noTE", "One.tla", "Two.cfg"])
        .current_dir(&directory)
        .output()
        .expect("the binary runs");
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert!(text.contains("Checking One.tla with One.cfg\n"), "{text}");
    assert!(text.contains("Checking Two.tla with Two.cfg\n"), "{text}");
    assert!(output.stderr.is_empty(), "{:?}", output.stderr);
    std::fs::remove_dir_all(directory).expect("removed");
}

// `-recover` of a directory without a readable `vars.chkpt`: TLC's FileNotFoundException, then
// the Finished line `TLC.process`'s finally block prints, recorded from TLC at d8fb231 with the
// time of the run left out.
#[test]
fn reports_a_checkpoint_it_cant_recover_as_tlc() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/recover-missing");
    for (is_tool, recorded) in [(false, "tlc.out"), (true, "tlc-tool.out")] {
        let expected = std::fs::read_to_string(fixture.join(recorded)).expect("TLC's output");
        let mut command = Command::new(env!("CARGO_BIN_EXE_tla-next"));
        if is_tool {
            command.arg("-tool");
        }
        let output = command
            .args(["-recover", "nope", "-config", "M.cfg", "M.tla"])
            .current_dir(&fixture)
            .output()
            .expect("the binary runs");
        // Windows words the failure to open a file differently, so the binary declines there.
        if cfg!(windows) {
            assert_eq!(
                String::from_utf8_lossy(&output.stderr),
                "tla-next: not native yet: -recover from a checkpoint\n"
            );
            assert_eq!(output.status.code(), Some(1));
            continue;
        }
        let actual = format!(
            "exit {}\n{}",
            output.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&output.stdout)
                .lines()
                .filter(|line| !line.starts_with("TLC2 Version"))
                .map(|line| {
                    if line.starts_with("Finished in ") {
                        "Finished in {time}\n".to_owned()
                    } else {
                        format!("{line}\n")
                    }
                })
                .collect::<String>()
        );
        assert_eq!(actual, expected, "-tool: {is_tool}");
    }
}
