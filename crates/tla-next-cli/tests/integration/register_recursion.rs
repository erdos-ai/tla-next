//! Recursive definitions that read a TLC register, which TLC reads again at each call however
//! often it was called with the same arguments: operators, with an EXCEPT and with as many
//! parameters as a memo table keys, functions, functions of functions, mutual recursion, one an
//! operator's argument reads it in, one a definition calls and one Next calls; and functions TLC
//! keeps once a use built them, in a LET and from its start on.
//! Full outputs were recorded with TLC d8fb231 and JDK 21.0.13+9.

use std::path::Path;
use std::process::Command;

use crate::common::{assert_declined, fixed, run_spec};

#[test]
fn reads_a_register_again_at_each_call_of_a_recursion() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/register-recursion");
    for case in [
        "definition",
        "function",
        "function-kept-lazy-inside",
        "function-of-functions",
        "kept-from-startup",
        "kept-in-let",
        "mutual-operators",
        "next-state",
        "operator",
        "operator-argument",
        "operator-with-except",
        "other-register",
        "recursive-argument",
        "six-parameters",
    ] {
        let fixture = fixtures.join(case);
        let read =
            |file: &str| std::fs::read_to_string(fixture.join(file)).expect("a recorded file");
        let exit: i32 = read("tlc.exit").trim().parse().expect("an exit code");
        for threads in ["1", "4"] {
            let metadata = std::env::temp_dir().join(format!(
                "tla-next-register-recursion-{case}-{threads}-{}",
                std::process::id()
            ));
            let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
                .args(["-workers", "1", "-fp", "0", "-seed", "4"])
                .args(["-noGenerateSpecTE", "-config", "M.cfg", "-metadir"])
                .arg(&metadata)
                .arg("M.tla")
                .current_dir(&fixture)
                .env("TLA_NEXT_WORKERS", threads)
                .env("TLA_NEXT_SHARED_LEVEL", "1")
                .output()
                .expect("the binary runs");
            let text = String::from_utf8_lossy(&output.stdout);
            assert_eq!(output.status.code(), Some(exit), "{case}: {text}");
            assert_eq!(
                fixed(&text),
                fixed(&read("tlc.txt")),
                "{case} on {threads} threads"
            );
            let _ = std::fs::remove_dir_all(metadata);
        }
    }
}

// As TLC ran them at d8fb231, which keeps a function once a use as a value built it. The engine
// doesn't know which of these uses do, so it declines where the function it built then and the one
// it would build now differ.
#[test]
fn declines_a_recursive_function_that_may_be_kept_from_before_a_register_changed() {
    let check = |others: &str, invariant: &str| {
        let spec = format!(
            "---- MODULE Stop ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0 /\\ TLCSet(1, 0)\nNext == x < 5 /\\ x' = x + 1 /\\ TLCSet(1, x + 1)\nInv == LET {others} f[i \\in 0..2] == IF i = 0 THEN TLCGet(1) ELSE f[i - 1] IN {invariant}\n====\n"
        );
        run_spec(
            "register-let",
            &spec,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
    };
    for (others, invariant) in [
        ("", "f \\in {f} /\\ TLCSet(1, 50) /\\ f[1] < 50"),
        (
            "",
            "LET g(z) == f IN g(0) = g(1) /\\ TLCSet(1, 50) /\\ g(2)[1] < 50",
        ),
        (
            "",
            "LET h[i \\in 0..2] == TLCGet(1) IN LET RECURSIVE q(_) q(n) == IF n = 0 THEN IF h = h THEN h[1] ELSE 0 ELSE q(n - 1) IN q(1) < 40 /\\ TLCSet(1, 50) /\\ q(1) < 50",
        ),
    ] {
        let (output, directory) = check(others, invariant);
        assert_declined(
            &output,
            "the engine stopped: unsupported: a definition or an argument that reads a register, evaluated more than once",
            &format!("{others} {invariant}"),
        );
        std::fs::remove_dir_all(directory).expect("removed");
    }
    for (others, invariant) in [
        ("", "f[1] < 9 /\\ TLCSet(1, 50) /\\ f[1] = 50"),
        ("", "f = f /\\ TLCSet(1, 50) /\\ f[1] < 50"),
        ("", "f \\in {f} /\\ TLCSet(2, 50) /\\ f[1] < 50"),
        (
            "",
            "f = f /\\ {a \\in {IF TLCSet(1, 50) THEN 0 ELSE 0} : TRUE} = {0} /\\ f[1] < 50",
        ),
        (
            "",
            "LET g[j \\in IF f = f THEN {0} ELSE {}] == 0 IN g[0] = 0 /\\ TLCSet(1, 50) /\\ f[1] < 50",
        ),
        (
            "RECURSIVE a(_), b(_) a(n) == IF n = 0 THEN b(n) ELSE a(n - 1) b(n) == IF n = 9 THEN a(n) ELSE TLCSet(1, 50)",
            "f = f /\\ a(1) /\\ f[1] < 50",
        ),
        ("g(a) == a", "f = f /\\ g(TRUE)"),
        ("h[j \\in 0..1] == j", "f = f /\\ h[0] = 0"),
    ] {
        let (output, directory) = check(others, invariant);
        assert_eq!(output.status.code(), Some(0), "{others} {invariant}");
        std::fs::remove_dir_all(directory).expect("removed");
    }
}
