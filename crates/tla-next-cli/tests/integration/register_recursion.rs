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

// A table that fills up is emptied, and forgets what the evaluations that run have read of it,
// which TLC may keep. As TLC ran them at d8fb231, which finds no error in any, with as many states
// as each says. In the first two a register changes after such a read, and in the others none does.
#[test]
fn follows_or_declines_a_recursion_whatever_room_its_table_has() {
    let single = "RECURSIVE S(_)\nS(n) == IF n >= 10 THEN 0 ELSE IF n = 0 THEN TLCGet(1) ELSE S(n - 1)\nFill == \\A k \\in 10..20 : S(k) = 0 /\\ S(k) = 0 /\\ S(k) = 0";
    let keyed = |read: &str| {
        format!(
            "RECURSIVE S(_, _)\nS(n, r) == IF n % 10 = 0 THEN {read} ELSE S(n - 1, r)\nInv == TLCGet(\"distinct\") >= 0 /\\ \\A k \\in (x * 20)..((x + 1) * 20) : S(k, 1) >= 0\nNext == x < 3 /\\ x' = x + 1"
        )
    };
    for (definitions, states, may_decline) in [
        (
            format!(
                "{single}\nInv == LET h[i \\in 0..2] == S(i) IN h = h /\\ TLCSet(1, 50) /\\ Fill /\\ h[1] = 5 /\\ TLCSet(1, 5)\nNext == x < 2 /\\ x' = x + 1"
            ),
            3,
            true,
        ),
        (
            format!(
                "{single}\nStep(h) == h = h /\\ \\E i \\in 1..2 : h[1] = 5 /\\ x' = i\nNext == x = 0 /\\ Step([i \\in 0..2 |-> S(i)])\nInv == x = 0 \\/ (Fill /\\ S(1) >= 0 /\\ TLCSet(1, 50 + x))"
            ),
            3,
            true,
        ),
        (keyed("TLCGet(r)"), 4, false),
        (keyed("TLCGetOrDefault(r, 0)"), 4, false),
    ] {
        let directory = std::env::temp_dir().join(format!(
            "tla-next-register-room-{}-{}",
            definitions.len(),
            std::process::id()
        ));
        std::fs::create_dir_all(&directory).expect("a directory");
        std::fs::write(
            directory.join("Room.tla"),
            format!(
                "---- MODULE Room ----\nEXTENDS Naturals, TLC, TLCExt\nVARIABLE x\n{definitions}\nInit == x = 0 /\\ TLCSet(1, 5)\n====\n"
            ),
        )
        .expect("a module");
        std::fs::write(
            directory.join("Room.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("a configuration");
        for entries in 1..=16 {
            let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
                .args(["-workers", "1", "-fp", "0", "-noGenerateSpecTE", "Room"])
                .current_dir(&directory)
                .env("TLA_NEXT_TEST_MEMO_ENTRIES", entries.to_string())
                .output()
                .expect("the binary runs");
            let printed = [&output.stdout[..], &output.stderr[..]].concat();
            let printed = String::from_utf8_lossy(&printed);
            let is_declined = printed.contains("evaluated again after the register changed");
            let is_followed = printed.contains("No error has been found")
                && printed.contains(&format!("{states} distinct states found"));
            assert!(
                is_followed || may_decline && is_declined,
                "{definitions} with room for {entries}: {printed}"
            );
        }
        std::fs::remove_dir_all(directory).expect("removed");
    }
}
