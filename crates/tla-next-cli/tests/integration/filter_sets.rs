//! The set S of a filter {x \in S : P}, which the analyses of an expression must see with the rest
//! of it, against TLC built at d8fb231.

use crate::common::stdout;
use std::process::{Command, Output};

fn check(test: &str, spec: &str, config: &str, workers: &str) -> Output {
    let directory =
        std::env::temp_dir().join(format!("tla-next-filter-{test}-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    std::fs::write(directory.join("Filter.tla"), spec).expect("the spec");
    let config = format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n{config}");
    std::fs::write(directory.join("Filter.cfg"), config).expect("the configuration");
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args([
            "-noTE", "-seed", "1", "-fp", "0", "-workers", workers, "Filter",
        ])
        .current_dir(&directory)
        .output()
        .expect("the binary runs");
    let _ = std::fs::remove_dir_all(directory);
    output
}

// A run of a counter whose step also takes `conjunct`, up to the violation at 1.
fn step(test: &str, conjunct: &str) -> Output {
    let spec = format!(
        "---- MODULE Filter ----\nEXTENDS Integers, FiniteSets, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1 /\\ {conjunct}\nInv == x < 1\n====\n"
    );
    check(test, &spec, "", "1")
}

// The same counter printed through an ALIAS that also gives `y`.
fn alias(test: &str, definitions: &str, y: &str) -> Output {
    let spec = format!(
        "---- MODULE Filter ----\nEXTENDS Integers, FiniteSets, TLC\nVARIABLE x\n{definitions}\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == x < 1\nAl == [x |-> x, y |-> {y}]\n====\n"
    );
    check(test, &spec, "ALIAS Al\n", "1")
}

// The lines of the trace but its headers and the values of x.
fn shown(output: &Output) -> Vec<String> {
    let text = stdout(output);
    let start = text
        .find("Error: The behavior up to this point is:")
        .unwrap_or_else(|| {
            panic!(
                "no trace: {text}{}",
                String::from_utf8_lossy(&output.stderr)
            )
        });
    text[start..]
        .lines()
        .skip(1)
        .take_while(|line| !line.contains("states generated"))
        .filter(|line| {
            !line.is_empty()
                && !line.starts_with("State ")
                && !line.trim_start_matches("/\\ ").starts_with("x = ")
        })
        .map(str::to_owned)
        .collect()
}

fn assert_declines(output: &Output, reason: &str) {
    assert_eq!(output.status.code(), Some(1), "{}", stdout(output));
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        format!("tla-next: not native yet: {reason}\n")
    );
}

#[test]
fn sees_a_register_a_filters_set_sets() {
    // TLC reads v once, so that Init has its state, and finds Inv violated; reading the register
    // again where v is named again finds 5, no initial state and so no error.
    let spec = "---- MODULE Filter ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0 /\\ TLCSet(1, 1) /\\ LET v == TLCGet(1) IN v < 5 /\\ {a \\in {TLCSet(1, 5)} : TRUE} # {} /\\ v < 5\nNext == x < 3 /\\ x' = x + 1\nInv == x < 2\n====\n";
    for workers in ["1", "4"] {
        assert_declines(
            &check(&format!("register-{workers}"), spec, "", workers),
            "the engine declined: unsupported: a definition or an argument that reads a register, evaluated more than once",
        );
    }
}

#[test]
fn sees_what_a_filters_set_prints() {
    // TLC evaluates an argument of constant level of TLCEval once, in the search.
    let eval = "TLCEval({a \\in {PrintT(\"e\")} : TRUE}) # {}";
    assert_eq!(shown(&step("eval", eval)), [""; 0]);
    // It applies the function it keeps lazy twice for each y, and evaluates each y again for the
    // counterexample.
    let applied =
        "LET f == [z \\in 1..2 |-> Cardinality({a \\in {PrintT(z)} : TRUE})] IN f[1] + f[1]";
    assert_eq!(
        shown(&alias("applied", "", applied)),
        [
            "1",
            "1",
            "/\\ y = 2",
            "1",
            "1",
            "/\\ y = 2",
            "1",
            "1",
            "1",
            "1"
        ]
    );
}

#[test]
fn sees_a_name_a_filters_set_reads() {
    // TLC prints these records as [a |-> 2, b |-> 1].
    assert_declines(
        &step(
            "order",
            "PrintT([v \\in {a \\in {x, 9} : TRUE} |-> [b |-> 1, a |-> 2]])",
        ),
        "rebuilding a trace: printing records in a function TLC may keep lazy, evaluated as the function of an application",
    );
}

#[test]
fn sees_a_recursive_call_in_a_filters_set() {
    // TLC finds n in the innermost call where it applies the LAMBDA, and gives y = 0 for both.
    let recursive = "RECURSIVE Q(_, _)\nQ(G(_), n) == IF n = 0 THEN G(0) ELSE ";
    let chosen = |lambda: &str| {
        format!("(CHOOSE b \\in {{a \\in {{Q(LAMBDA u : {lambda}, n - 1)}} : TRUE}} : TRUE)")
    };
    let one = format!("{recursive}{}", chosen("u + n"));
    let two = format!(
        "{recursive}Q(LAMBDA u : u + n, n - 1) + {}",
        chosen("u + 10 * n")
    );
    for (test, definitions, depth) in [("lambda", one, 3), ("lambdas", two, 2)] {
        assert_declines(
            &alias(test, &definitions, &format!("Q(LAMBDA u : u, {depth})")),
            "rebuilding a trace: a recursive operator passing a recursive call an operator that names its own bindings",
        );
    }
}

#[test]
fn takes_a_filters_set_as_evaluated_once() {
    // TLC evaluates the set as it builds the filter, and a predicate over a set enumeration too,
    // so that neither shows again as it applies the function again or enumerates the set. The
    // level a body reads each time stays the same.
    for (test, conjunct) in [
        (
            "domain",
            "LET f == [z \\in {a \\in {1, TLCGet(\"level\")} : TRUE} |-> x] IN f[1] = x /\\ f[1] = x",
        ),
        (
            "nested",
            "LET f == [z \\in {b \\in {a \\in {1, 2} : TLCGet(\"level\") > 0} : TRUE} |-> x] IN f[1] = x /\\ f[1] = x",
        ),
        (
            "lazy",
            "TLCEval({b \\in [b : {TLCGet(\"level\"), 7}, a : {x}] : TRUE}) # {}",
        ),
    ] {
        assert_eq!(shown(&step(test, conjunct)), [""; 0], "{test}");
    }
}

#[test]
fn declines_a_value_an_alias_may_keep() {
    // TLC keeps {1} for every state, but evaluates it at each where a module loads TLCExt.
    assert_declines(
        &alias("alias", "", "TLCEval({a \\in {TLCGet(\"level\")} : TRUE})"),
        "rebuilding a trace: TLCEval of an argument TLC may keep or evaluate again",
    );
}

#[test]
fn applies_again_a_function_that_reads_the_level() {
    // The trace evaluator words the failure, as 3 isn't in the domain, applying the function each
    // time before.
    let output = step(
        "level",
        "LET f == [z \\in {a \\in {2, x + 1} : TRUE} |-> Cardinality({a \\in {TLCGet(\"level\")} : TRUE})] IN f[1] = 1 /\\ f[2] = 1 /\\ f[3] = 1",
    );
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(75), "{text}");
    let failure = ": In applying the function\n<<1, 1>>,\nthe first argument is:\n3\nwhich is not in its domain.\n";
    assert!(text.contains(failure), "{text}");
}
