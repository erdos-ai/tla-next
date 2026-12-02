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

fn run(directory: &Path, spill_at: Option<&str>, args: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_prove-it"));
    command.args(args).current_dir(directory);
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

fn check_spilled(test: &str, spec: &str, config: &str, dumps: bool, printed: &str) {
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
    let check = |spill_at| {
        let output = run(&directory, spill_at, args);
        let dumped = std::fs::read_to_string(directory.join("states.dump")).unwrap_or_default();
        (
            output.status.code(),
            undated(&fixed(&format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            ))),
            dumped,
        )
    };
    let memory = check(None);
    assert!(memory.1.contains(printed), "{test}: {}", memory.1);
    for states in ["1", "6", "20"] {
        assert_eq!(
            check(Some(states)),
            memory,
            "{test}, on disk past {states} states"
        );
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
        "Error: Invariant Inv is violated.",
    );
}

#[test]
fn reports_the_same_deadlock() {
    check_spilled(
        "deadlock",
        GRID,
        "CONSTANT N = 30\nINIT Init\nNEXT Next\n",
        false,
        "Error: Deadlock reached.",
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
        "Error: Temporal property Live was violated.",
    );
}

#[test]
fn completes_with_the_same_counts() {
    check_spilled(
        "complete",
        &format!("{GRID}Inv == x + y <= 2 * N\n"),
        "CONSTANT N = 30\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        true,
        "Model checking completed. No error has been found.",
    );
}
