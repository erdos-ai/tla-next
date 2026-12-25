//! Recursive definitions that read a TLC register, which TLC reads again at each call however
//! often it was called with the same arguments: operators, with an EXCEPT and with as many
//! parameters as a memo table keys, functions, functions of functions, mutual recursion, one an
//! operator's argument reads it in, one a definition calls and one Next calls, one that calls
//! itself twice, and one beside a write to another register.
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
        "function-of-functions",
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

// TLC reads some of these again and keeps others from their first use (`LazyValue`,
// `FcnLambdaValue.toFcnRcd`). The engine doesn't tell which, so it stops where a call gives another
// value than it gave before a change within the same evaluation, or one TLC may have kept from its
// start on.
#[test]
fn declines_a_recursion_whose_value_changes_within_an_evaluation() {
    let check = |definitions: &str, invariant: &str| {
        let spec = format!(
            "---- MODULE Stop ----\nEXTENDS Naturals, TLC\nVARIABLE x\nRead(F(_), k) == F(k)\nRECURSIVE S(_)\nS(n) == IF n = 0 THEN TLCGet(1) ELSE S(n - 1)\n{definitions}\nInit == x = 0 /\\ TLCSet(1, 0)\nNext == x < 5 /\\ x' = x + 1 /\\ TLCSet(1, x + 1)\nInv == {invariant}\n====\n"
        );
        run_spec(
            "register-change",
            &spec,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
    };
    let function = "f[i \\in 0..2] == IF i = 0 THEN TLCGet(1) ELSE f[i - 1]";
    let hidden = "f[i \\in 0..2] == IF i = 0 THEN Read(TLCGet, 1) ELSE f[i - 1]";
    for (definitions, invariant) in [
        ("", "S(2) < 9 /\\ TLCSet(1, 50) /\\ S(2) = 50".to_owned()),
        (
            "",
            format!("LET {function} IN f = f /\\ TLCSet(1, 50) /\\ f[1] < 50"),
        ),
        (
            "",
            "LET h[i \\in 0..2] == S(i) IN h = h /\\ TLCSet(1, 50) /\\ h[1] < 50".to_owned(),
        ),
        (hidden, "f = f /\\ f[0] < 2".to_owned()),
    ] {
        let (output, directory) = check(definitions, &invariant);
        assert_declined(
            &output,
            "the engine stopped: unsupported: a recursion that reads a register, evaluated again after the register changed",
            &format!("{definitions} {invariant}"),
        );
        std::fs::remove_dir_all(directory).expect("removed");
    }
    for invariant in [
        "S(2) < 9 /\\ TLCSet(2, 50) /\\ S(2) = x".to_owned(),
        "S(2) = x /\\ TLCSet(1, x) /\\ S(2) = x".to_owned(),
        format!("LET {function} IN f = f /\\ TLCSet(2, x) /\\ f[1] = x"),
        "TLCSet(1, x + 7) /\\ S(2) = x + 7 /\\ TLCSet(1, x)".to_owned(),
    ] {
        let (output, directory) = check("", &invariant);
        assert_eq!(output.status.code(), Some(0), "{invariant}");
        std::fs::remove_dir_all(directory).expect("removed");
    }
}

// A table that fills up while an evaluation runs forgets what that evaluation read, and TLC keeps
// it in h. Only the last invariant changes no register the forgotten calls read.
#[test]
fn declines_a_changed_recursion_once_its_table_forgot_what_the_evaluation_read() {
    for (invariant, declines) in [
        (
            "LET h[i \\in 0..2] == S(i) IN h = h /\\ TLCSet(1, 50) /\\ Big /\\ h[1] = 5 /\\ TLCSet(1, 5)",
            true,
        ),
        (
            "S(1) = 5 /\\ TLCSet(1, 50) /\\ Big /\\ S(1) = 50 /\\ TLCSet(1, 5)",
            true,
        ),
        (
            "LET h[i \\in 0..2] == S(i) IN h = h /\\ TLCSet(2, 50) /\\ Big /\\ h[1] = 5",
            false,
        ),
    ] {
        let directory = std::env::temp_dir().join(format!(
            "tla-next-register-room-{}-{}",
            invariant.len(),
            std::process::id()
        ));
        std::fs::create_dir_all(&directory).expect("a directory");
        std::fs::write(
            directory.join("Room.tla"),
            format!(
                "---- MODULE Room ----\nEXTENDS Naturals, TLC\nVARIABLE x\nRECURSIVE S(_)\nS(n) == IF n >= 10 THEN 0 ELSE IF n = 0 THEN TLCGet(1) ELSE S(n - 1)\nBig == \\A k \\in 10..40 : S(k) = 0\nInit == x = 0 /\\ TLCSet(1, 5)\nNext == x < 3 /\\ x' = x + 1\nInv == {invariant}\n====\n"
            ),
        )
        .expect("a module");
        std::fs::write(
            directory.join("Room.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("a configuration");
        for entries in ["4", "16", "1000"] {
            let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
                .args(["-workers", "1", "-fp", "0", "-noGenerateSpecTE", "Room"])
                .current_dir(&directory)
                .env("TLA_NEXT_TEST_MEMO_ENTRIES", entries)
                .output()
                .expect("the binary runs");
            let printed = [&output.stdout[..], &output.stderr[..]].concat();
            let printed = String::from_utf8_lossy(&printed);
            assert_eq!(
                printed.contains("evaluated again after the register changed"),
                declines,
                "{invariant} with {entries}: {printed}"
            );
            assert!(!printed.contains("violated"), "{invariant}: {printed}");
        }
        std::fs::remove_dir_all(directory).expect("removed");
    }
}
