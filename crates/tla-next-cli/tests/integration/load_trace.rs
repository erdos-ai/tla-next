//! `-loadTrace json <file>`, against what TLC built at d8fb231 printed for the specs in
//! tests/load-trace: `LoadInvariant.out` in TLC's default replaying the trace that `-tool
//! -dumpTrace json LoadInvariant.json` wrote of an invariant violation, `LoadInvariant.noTE.out` replaying it with `-noTE`,
//! `LoadPartial.tool.out` and
//! `LoadPartial.workers.out` with `-tool` (and `-workers 2`) replaying a trace of one of the spec's
//! two variables and of a variable the spec lacks, whose VIEW keeps apart the states of each level
//! past the trace, and `LevelView.tool.out` with `-tool`, a VIEW of the configuration's that reads
//! TLCGet("level").

use crate::common;

use std::path::PathBuf;
use std::process::Command;

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/load-trace")
        .join(name)
}

// Runs the binary with TLC's command line in a directory of its own holding the spec, its
// configuration and the trace, and gives its exit code and what it printed.
fn run(test: &str, spec: &str, args: &[&str]) -> (i32, String) {
    let directory =
        std::env::temp_dir().join(format!("tla-next-load-trace-{test}-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    for name in [
        format!("{spec}.tla"),
        format!("{spec}.cfg"),
        format!("{spec}.json"),
    ] {
        if fixture(&name).exists() {
            std::fs::copy(fixture(&name), directory.join(&name)).expect("the fixture");
        }
    }
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["tlc2.TLC"].iter().chain(args).chain([&spec]))
        .current_dir(&directory)
        .output()
        .expect("the binary runs");
    let _ = std::fs::remove_dir_all(&directory);
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned()
            + &String::from_utf8_lossy(&output.stderr),
    )
}

// What a run prints but its times, its machine, where the files it parses are, its progress
// (which comes once a minute) and the epoch naming the trace exploration spec.
fn normalize(text: &str) -> String {
    let mut lines = Vec::new();
    for line in text.lines() {
        if line.starts_with("Progress(") || line.contains("MSG 2200") {
            continue;
        }
        let timed = [
            "TLC2 Version ",
            "Running breadth-first search ",
            "Starting... ",
            "Finished in ",
            "Trace exploration spec path: ",
        ]
        .into_iter()
        .find(|prefix| line.starts_with(prefix));
        let line = match (timed, line.strip_prefix("Parsing file ")) {
            (Some(prefix), _) => prefix.to_owned(),
            (None, Some(path)) => {
                let name = path.rsplit(['/', '\\']).next().unwrap_or(path);
                format!("Parsing file {name}")
            }
            _ if line.starts_with("Finished computing initial states") => line
                .rsplit_once(" at ")
                .map_or(line, |(head, _)| head)
                .to_owned(),
            _ => line.to_owned(),
        };
        lines.push(line);
    }
    lines.join("\n")
}

#[test]
fn replays_a_trace_as_tlc() {
    for (test, spec, args, expected, code) in [
        (
            "invariant",
            "LoadInvariant",
            &["-loadTrace", "json", "LoadInvariant.json"][..],
            "LoadInvariant.out",
            12,
        ),
        (
            "invariant-no-te",
            "LoadInvariant",
            &["-loadTrace", "json", "LoadInvariant.json", "-noTE"][..],
            "LoadInvariant.noTE.out",
            12,
        ),
        (
            "partial",
            "LoadPartial",
            &["-tool", "-loadTrace", "JSON", "LoadPartial.json"][..],
            "LoadPartial.tool.out",
            0,
        ),
        (
            "workers",
            "LoadPartial",
            &[
                "-tool",
                "-workers",
                "2",
                "-loadTrace",
                "json",
                "LoadPartial.json",
            ][..],
            "LoadPartial.workers.out",
            0,
        ),
        (
            "print-loaded-view",
            "LoadInvariant",
            &[
                "-view",
                "-noTE",
                "-tool",
                "-seed",
                "1",
                "-fp",
                "0",
                "-loadTrace",
                "json",
                "LoadInvariant.json",
            ][..],
            "LoadInvariant.view.out",
            12,
        ),
        (
            "level-view",
            "LevelView",
            &["-tool"][..],
            "LevelView.tool.out",
            12,
        ),
    ] {
        let (actual_code, actual) = run(test, spec, args);
        let tlc = std::fs::read_to_string(fixture(expected)).expect("TLC's output");
        if cfg!(windows) && test == "invariant" {
            assert_eq!(actual_code, 1, "{test}");
            assert_eq!(
                actual,
                format!(
                    "tla-next: not native yet: {}\n",
                    common::DECLINED_TRACE_SPEC
                )
            );
            continue;
        }
        assert_eq!(normalize(&actual), normalize(&tlc), "{test}");
        assert_eq!(actual_code, code, "{test}");
    }
}

#[test]
fn declines_what_it_does_not_replay() {
    for (args, reason) in [
        (
            &["-loadTrace", "tlc", "LoadInvariant.bin"][..],
            "-loadTrace tlc, whose file the evaluator doesn't read",
        ),
        (
            &["-loadTrace", "json", "missing.json"][..],
            "-loadTrace of a file that isn't a JSON trace of values the binary writes",
        ),
        (
            &["-simulate", "-loadTrace", "json", "LoadInvariant.json"][..],
            "-loadTrace in DFID or a simulation",
        ),
    ] {
        let (_, actual) = run("decline", "LoadInvariant", args);
        assert!(
            actual.contains(&format!("tla-next: not native yet: {reason}")),
            "{args:?}: {actual}"
        );
    }
}
