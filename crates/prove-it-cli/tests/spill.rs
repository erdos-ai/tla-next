mod common;

use std::path::Path;
use std::process::{Command, Output};

use common::fixed;

const GRID: &str = "EXTENDS Naturals
CONSTANT N
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == \\/ x < N /\\ x' = x + 1 /\\ UNCHANGED y
        \\/ y < N /\\ y' = y + 1 /\\ UNCHANGED x
";

fn run(directory: &Path, workers: &str, spill_at: Option<&str>, args: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_prove-it"));
    command
        .args(["-workers", workers])
        .args(args)
        .current_dir(directory)
        .env("PROVE_IT_SHARED_LEVEL", "1");
    match spill_at {
        Some(states) => command.env("PROVE_IT_SPILL_AT", states),
        None => command.env_remove("PROVE_IT_SPILL_AT"),
    };
    command.output().expect("the binary runs")
}

fn undated(text: &str) -> String {
    let shape = b"dddd-dd-dd dd:dd:dd";
    let bytes = text.as_bytes();
    let mut kept = Vec::with_capacity(bytes.len());
    let mut at = 0;
    while at < bytes.len() {
        let is_dated = bytes.len() - at >= shape.len()
            && shape.iter().zip(&bytes[at..]).all(|(&shape, &byte)| {
                if shape == b'd' {
                    byte.is_ascii_digit()
                } else {
                    byte == shape
                }
            });
        if is_dated {
            at += shape.len();
        } else {
            kept.push(bytes[at]);
            at += 1;
        }
    }
    String::from_utf8(kept).expect("text")
}

fn check_spilled(
    test: &str,
    spec: &str,
    config: &str,
    dumps: bool,
    expected: (i32, &str),
    workers: &[&str],
) {
    let directory =
        std::env::temp_dir().join(format!("prove-it-cli-spill-{test}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).expect("a directory");
    std::fs::write(
        directory.join("M.tla"),
        format!("---- MODULE M ----\n{spec}====\n"),
    )
    .expect("a spec");
    std::fs::write(directory.join("M.cfg"), config).expect("a configuration");
    let args: &[&str] = if dumps {
        &["-noTE", "-dump", "states", "M"]
    } else {
        &["-noTE", "M"]
    };
    let check = |workers, spill_at| {
        let output = run(&directory, workers, spill_at, args);
        let dumped = dumps.then(|| {
            let path = directory.join("states.dump");
            let dumped = std::fs::read(&path).expect("the state dump");
            std::fs::remove_file(path).expect("removed the dump");
            dumped
        });
        let stdout = fixed(&String::from_utf8_lossy(&output.stdout));
        let stdout = if workers == "1" {
            stdout
        } else {
            // Timed progress reports include rates, unlike the final progress report.
            stdout
                .lines()
                .filter(|line| !(line.starts_with("Progress(") && line.contains(" s/min), ")))
                .collect::<Vec<_>>()
                .join("\n")
        };
        (
            output.status.code(),
            undated(&stdout),
            output.stderr,
            dumped,
        )
    };
    for workers in workers {
        let memory = check(workers, None);
        assert_eq!(memory.0, Some(expected.0), "{test}: {}", memory.1);
        assert!(memory.1.contains(expected.1), "{test}: {}", memory.1);
        for states in ["1", "6", "20"] {
            assert_eq!(
                check(workers, Some(states)),
                memory,
                "{test}, {workers} workers, on disk past {states} states"
            );
        }
    }
    std::fs::remove_dir_all(directory).expect("removed");
}

#[test]
fn reports_the_same_invariant_violation() {
    check_spilled(
        "invariant",
        &format!("{GRID}Inv == ~(x = N /\\ y = N - 3)\n"),
        "CONSTANT N = 30\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        true,
        (12, "Error: Invariant Inv is violated."),
        &["1"],
    );
}

#[test]
fn replays_an_invariant_error_against_spilled_fingerprints() {
    check_spilled(
        "invariant-replay",
        "EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \\/ x' = 0
        \\/ x' = x + 1
        \\/ x = 41 /\\ x' = 43
Inv == IF x < 42 THEN TRUE ELSE 1
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        true,
        (
            75,
            "85 states generated, 44 distinct states found, 0 states left on queue.",
        ),
        &["1"],
    );
}

#[test]
fn reports_the_same_deadlock() {
    check_spilled(
        "deadlock",
        GRID,
        "CONSTANT N = 30\nINIT Init\nNEXT Next\n",
        false,
        (11, "Error: Deadlock reached."),
        &["1"],
    );
}

#[test]
fn reports_the_same_temporal_violation() {
    check_spilled(
        "temporal",
        "EXTENDS Naturals
CONSTANT N
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == \\/ x' = (x + 1) % N /\\ UNCHANGED y
        \\/ y' = 1 - y /\\ UNCHANGED x
Spec == Init /\\ [][Next]_<<x, y>> /\\ WF_<<x, y>>(Next)
Live == <>[](y = 0 \\/ x = N - 1)
",
        "CONSTANT N = 25\nSPECIFICATION Spec\nPROPERTY Live\n",
        false,
        (13, "Error: Temporal property Live was violated."),
        &["1", "4"],
    );
}

#[test]
fn completes_with_the_same_counts() {
    check_spilled(
        "complete",
        &format!("{GRID}Inv == x + y <= 2 * N\n"),
        "CONSTANT N = 30\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        true,
        (
            0,
            "1861 states generated, 961 distinct states found, 0 states left on queue.",
        ),
        &["1", "4"],
    );
}
