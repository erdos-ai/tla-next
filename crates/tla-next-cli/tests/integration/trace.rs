//! The binary as TLC runs by default, recording the trace for its trace exploration spec,
//! against TLC built at d8fb231.

use crate::common;

use std::path::PathBuf;
use std::process::{Command, Output};

use crate::common::stdout;

// Writes the spec and its configuration to a directory of their own and checks them with TLC's
// command line and the arguments, without -noTE.
fn run_spec(test: &str, spec: &str, config: &str, args: &[&str]) -> (Output, PathBuf) {
    let directory =
        std::env::temp_dir().join(format!("tla-next-trace-{test}-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let name = spec
        .split_whitespace()
        .nth(2)
        .expect("the module's name")
        .to_string();
    std::fs::write(directory.join(format!("{name}.tla")), spec).expect("the spec");
    std::fs::write(directory.join(format!("{name}.cfg")), config).expect("the configuration");
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(args.iter().chain([&name.as_str()]))
        .current_dir(&directory)
        .output()
        .expect("the binary runs");
    (output, directory)
}

#[test]
fn checks_as_tlc_does_by_default_where_it_records_the_trace() {
    // TLC's default records the trace for its trace exploration spec: SANY parses _TLCTrace and
    // the modules it uses with the spec, and TLC loads Integers' methods over Naturals', so
    // -1 \\div 2 is -1 and >= names itself (TLC at d8fb231).
    let spec = "---- MODULE Succ ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == x <= 3\n====\n";
    let (output, directory) = run_spec(
        "trace-default",
        spec,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &[],
    );
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    let parsed: Vec<&str> = text
        .lines()
        .filter_map(|line| line.strip_prefix("Parsing file "))
        .map(|path| {
            let file = path.rsplit(['/', '\\']).next().unwrap_or(path);
            file.strip_suffix(".tla").unwrap_or(file)
        })
        .collect();
    assert_eq!(
        parsed,
        [
            "Succ",
            "Naturals",
            "_TLCTrace",
            "TLC",
            "TLCExt",
            "Sequences",
            "FiniteSets",
            "Integers"
        ],
        "{text}"
    );
    assert!(
        text.contains("Semantic processing of module Naturals\nSemantic processing of module Sequences\nSemantic processing of module FiniteSets\nSemantic processing of module TLC\nSemantic processing of module Integers\nSemantic processing of module TLCExt\nSemantic processing of module _TLCTrace\nSemantic processing of module Succ\nLinting of module TLCExt\nLinting of module _TLCTrace\nLinting of module Succ\nStarting... ("),
        "{text}"
    );
    std::fs::remove_dir_all(directory).expect("removed");
    for (test, assumption, expected) in [
        (
            "trace-divide",
            "ASSUME PrintT((0 - 1) \\div 2)\nASSUME PrintT((0 - 2147483647 - 1) \\div (0 - 1))",
            "\n-1\nError: Evaluating assumption line 7, col 8 to line 7, col 48 of module Arith failed.\nOverflow when computing -2147483648 \\div -1\n",
        ),
        (
            "trace-geq",
            "ASSUME TRUE\nASSUME \"a\" >= 1",
            "\nError: Evaluating assumption line 7, col 8 to line 7, col 15 of module Arith failed.\nThe first argument of >= should be an integer, but instead it is:\n\"a\"\n",
        ),
    ] {
        let spec = format!(
            "---- MODULE Arith ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\n{assumption}\n====\n"
        );
        let (output, directory) = run_spec(test, &spec, "INIT Init\nNEXT Next\n", &[]);
        let text = stdout(&output);
        assert_eq!(output.status.code(), Some(10), "{text}");
        assert!(text.contains(expected), "{text}");
        std::fs::remove_dir_all(directory).expect("removed");
    }
}

#[test]
fn writes_the_trace_file_of_a_counterexample() {
    // TLC writes the trace's file for any counterexample, gzipped, beside the trace exploration
    // spec for a trace of two states or more. Its tokens are the binary's own, so it is checked
    // by what TLC's -loadTrace rebuilds from it (scripts/differential.ts, --modes te).
    let spec = "---- MODULE Viol ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 2\n====\n";
    let (output, directory) = run_spec(
        "trace-counterexample",
        spec,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[],
    );
    if cfg!(windows) {
        common::assert_declined(&output, common::DECLINED_TRACE_SPEC, "counterexample");
        std::fs::remove_dir_all(directory).expect("removed");
        return;
    }
    let text = format!(
        "{}{}",
        stdout(&output),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(12), "{text}");
    let mut written: Vec<String> = std::fs::read_dir(&directory)
        .expect("the directory")
        .map(|entry| {
            entry
                .expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .filter(|name| name.starts_with("Viol_TTrace_"))
        .collect();
    written.sort();
    let extensions: Vec<&str> = written
        .iter()
        .map(|name| name.rsplit('.').next().unwrap_or_default())
        .collect();
    assert_eq!(extensions, ["bin", "tla"], "{text}");
    let bytes = std::fs::read(directory.join(&written[0])).expect("the trace file");
    assert_eq!(
        bytes.get(..2),
        Some([0x1f, 0x8b].as_slice()),
        "a gzip member"
    );
    std::fs::remove_dir_all(directory).expect("removed");
}

#[test]
fn writes_the_spec_after_an_error_after_a_behavior_where_tlc_records_the_trace() {
    // TLC records the behavior it prints before any error, so it writes the trace exploration
    // spec for an Assert that fails in an action (exit 14) and for an invariant that fails to
    // evaluate (exit 76) as for a counterexample: at d8fb231, Stop_TTrace_<epoch>.tla and its path
    // after both, and no trace file. tests/te_spec.rs checks the spec's text.
    for (name, spec, config, exit) in [
        (
            "trace-assert",
            "---- MODULE Stop ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1 /\\ Assert(x < 1, \"x is one\")\n====\n",
            "INIT Init\nNEXT Next\n",
            14,
        ),
        (
            "trace-invariant",
            "---- MODULE Stop ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == IF x = 1 THEN 1 ELSE TRUE\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            76,
        ),
    ] {
        let (output, directory) = run_spec(name, spec, config, &[]);
        if cfg!(windows) {
            common::assert_declined(&output, common::DECLINED_TRACE_SPEC, name);
            std::fs::remove_dir_all(directory).expect("removed");
            continue;
        }
        let text = stdout(&output);
        assert_eq!(output.status.code(), Some(exit), "{name}: {text}");
        let line = text.lines().last().unwrap_or_default();
        let path = line
            .strip_prefix("Trace exploration spec path: ./")
            .unwrap_or_else(|| panic!("{name}: {text}"));
        assert!(directory.join(path).exists(), "{name}: {path}");
        let files = std::fs::read_dir(&directory)
            .expect("the directory")
            .filter(|entry| {
                entry
                    .as_ref()
                    .expect("an entry")
                    .file_name()
                    .to_string_lossy()
                    .contains("_TTrace_")
            })
            .count();
        assert_eq!(files, 1, "{name}");
        std::fs::remove_dir_all(directory).expect("removed");
    }
}

#[test]
fn reports_a_module_of_the_users_that_the_trace_exploration_spec_uses() {
    // SANY analyzes the modules TLC adds for the trace exploration spec with the spec's, so a
    // TLCExt beside the spec that fails its analysis fails TLC's run, though the spec doesn't use
    // it (TLC at d8fb231 reports "Unknown operator: `Unknown'." in TLCExt, then _TLCTrace's own).
    let directory =
        std::env::temp_dir().join(format!("tla-next-trace-users-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let files = [
        (
            "M.tla",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n",
        ),
        ("M.cfg", "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"),
        (
            "TLCExt.tla",
            "---- MODULE TLCExt ----\nBad == Unknown\n====\n",
        ),
    ];
    for (name, text) in files {
        std::fs::write(directory.join(name), text).expect("a file");
    }
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .arg("M")
        .current_dir(&directory)
        .output()
        .expect("the binary runs");
    let text = format!(
        "{}{}",
        stdout(&output),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        text.contains("Semantic processing of module TLCExt\nSemantic errors:\n\n*** Errors: 1\n\nline 2, col 8 to line 2, col 14 of module TLCExt\n\nUnknown operator: `Unknown'.\n")
            && text.contains("Parsing or semantic analysis failed."),
        "{text}"
    );
    std::fs::remove_dir_all(directory).expect("removed");
}

#[test]
fn checks_the_other_specs_after_declining_a_counterexample() {
    // The binary checks each spec it's given in turn, as after any spec it declines: here one that
    // draws at random.
    let directory =
        std::env::temp_dir().join(format!("tla-next-trace-batch-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let files = [
        (
            "Viol.tla",
            "---- MODULE Viol ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x + RandomElement({1})\nInv == x < 2\n====\n",
        ),
        ("Viol.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
        (
            "Good.tla",
            "---- MODULE Good ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n",
        ),
        ("Good.cfg", "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"),
    ];
    for (name, text) in files {
        std::fs::write(directory.join(name), text).expect("a file");
    }
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["Viol", "Good"])
        .current_dir(&directory)
        .output()
        .expect("the binary runs");
    let text = format!(
        "{}{}",
        stdout(&output),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains("\ntla-next: not native yet: "), "{text}");
    assert!(text.contains("Checking Good.tla with Good.cfg\n"), "{text}");
    assert!(
        text.contains("Model checking completed. No error has been found."),
        "{text}"
    );
    std::fs::remove_dir_all(directory).expect("removed");
}

// What the binary prints from its report of a violation on.
fn violation_of(test: &str, definitions: &str, init: &str, invariant: &str) -> String {
    let spec = format!(
        "---- MODULE Start ----\nEXTENDS Integers, TLC\nVARIABLES x, y, n\n{definitions}\nInit == n = 0 /\\ {init}\nNext == n < 1 /\\ n' = n + 1 /\\ UNCHANGED <<x, y>>\nInv == {invariant}\n====\n"
    );
    let config = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (output, directory) = run_spec(test, &spec, config, &["-noTE", "-seed", "1", "-fp", "0"]);
    let _ = std::fs::remove_dir_all(directory);
    let text = stdout(&output);
    let start = text.find("Error: Invariant").unwrap_or_default();
    text[start..].to_owned()
}

#[test]
fn finds_the_initial_state_of_a_trace_in_a_set_too_large_to_build() {
    // Each set has more than 2^20 elements (TLC at d8fb231).
    for (test, set, value) in [
        ("functions", "[1..4 -> 0..32]", "<<0, 0, 0, 5>>"),
        (
            "records",
            "[b : 0..1023, a : 0..1024]",
            "[b |-> 0, a |-> 5]",
        ),
        ("tuples", "(0..1023) \\X (0..1024)", "<<0, 5>>"),
    ] {
        let init = format!("x \\in {set} /\\ y = 0");
        let text = violation_of(test, "", &init, &format!("x # {value}"));
        let expected = format!(
            "Error: Invariant Inv is violated by the initial state:\n/\\ n = 0\n/\\ x = {value}\n/\\ y = 0\n\nFinished in "
        );
        assert!(text.starts_with(&expected), "{set}: {text}");
    }
}

#[test]
fn shows_again_what_the_initial_predicate_shows_of_every_state() {
    // TLC walks all the initial states again for the trace (`Tool.getState`), and shows again
    // what the predicate shows of each (TLC at d8fb231).
    let constant = "Shown == PrintT(\"shown\") /\\ TLCGet(\"level\") >= 0";
    for (test, definitions, conjunct) in [
        ("print", "", "PrintT(\"shown\")"),
        ("print-definition", constant, "Shown"),
        (
            "print-filter",
            "",
            "{a \\in {PrintT(\"shown\")} : TRUE} # {}",
        ),
    ] {
        let init = format!("x \\in 1..4 /\\ {conjunct} /\\ y = 0");
        let text = violation_of(test, definitions, &init, "n < 1 \\/ x # 2");
        assert!(text.contains("State 2: <Next"), "{test}: {text}");
        assert_eq!(text.matches("\"shown\"").count(), 4, "{test}: {text}");
    }
}

#[test]
fn sets_again_the_registers_the_initial_predicate_sets_of_every_state() {
    // TLC's walk of the three initial states for the trace adds 3 to the 3 its search counted, and
    // its walk for the counterexample 3 more (TLC at d8fb231).
    let config = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let args = ["-noTE", "-seed", "1", "-fp", "0"];
    let check = |test: &str, variables: &str, conjunct: &str, unchanged: &str| {
        let spec = format!(
            "---- MODULE Counted ----\nEXTENDS Integers, TLC, TLCExt\nVARIABLES {variables}\nInit == x \\in 1..3 /\\ {conjunct} /\\ k = 0\nNext == k < 4 /\\ k' = k + 1 /\\ {unchanged} /\\ PrintT(TLCGetOrDefault(1, 0))\nInv == x < 3 \\/ k < 2\n====\n"
        );
        let (output, directory) = run_spec(test, &spec, config, &args);
        let _ = std::fs::remove_dir_all(directory);
        output
    };
    for (test, operator) in [("counted", "+"), ("counted-lambda", "LAMBDA a, b : a + b")] {
        let conjunct = format!("TLCGetAndSet(1, {operator}, 1, 0) >= 0");
        let text = stdout(&check(test, "x, k", &conjunct, "x' = x"));
        let start = text.find("Error: Invariant").unwrap_or_default();
        let counts: Vec<&str> = text[start..]
            .lines()
            .filter(|line| line.parse::<u32>().is_ok())
            .collect();
        assert_eq!(counts, ["6", "6", "9", "9"], "{operator}: {text}");
    }
    // A state that holds the count is none of the states TLC walks again, where TLC fails with a
    // NullPointerException.
    let output = check(
        "counted-state",
        "x, y, k",
        "y = TLCGetAndSet(1, +, 1, 0)",
        "x' = x /\\ y' = y",
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "tla-next: not native yet: no initial state is the trace's first\n"
    );
}
