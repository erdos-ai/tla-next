use crate::common::{run_named, stderr, stdout};

const OPTIONS: &[&str] = &[
    "-workers",
    "1",
    "-seed",
    "1",
    "-fp",
    "0",
    "-noTE",
    "-nowarning",
];

const COUNTER: &str = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = IF x < 3 THEN x + 1 ELSE x
====
";

#[test]
fn skips_the_final_liveness_check_with_multiple_workers() {
    let spec = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nLive == <>(x = 3)\n====\n";
    let config = "INIT Init\nNEXT Next\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
    let (output, directory) = run_named(
        "lncheck-off-workers",
        "M",
        (spec, config),
        &["-lncheck", "off", "-workers", "3", "-noTE", "M"],
    );
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert!(output.stderr.is_empty(), "{}", stderr(&output));
    let (_, progress) = text.split_once("Progress(3) at ").unwrap();
    assert_eq!(
        progress
            .split_once(": 3 states")
            .unwrap()
            .1
            .split_once("Finished in ")
            .unwrap()
            .0,
        " generated, 3 distinct states found, 0 states left on queue.\nModel checking completed. No error has been found.\n  Estimates of the probability that TLC did not check all reachable states\n  because two distinct states had the same fingerprint:\n  calculated (optimistic):  val = 0.0\n3 states generated, 3 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 3.\nThe average outdegree of the complete state graph is 1 (minimum is 0, the maximum 1 and the 95th percentile is 1).\n"
    );
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn reports_an_accepting_node_under_lncheck_off_with_one_state_and_multiple_workers() {
    let spec = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x\nProp == [](x = 0 => [](x # 0))\n====\n";
    let (output, directory) = run_named(
        "lncheck-off-single-state",
        "M",
        (spec, "SPECIFICATION Spec\nPROPERTY Prop\n"),
        &["-lncheck", "off", "-workers", "3", "-noTE", "M"],
    );
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(12), "{text}");
    assert!(output.stderr.is_empty(), "{}", stderr(&output));
    assert!(text.contains("Error: Temporal property Prop was violated.\n\nError: The following behavior constitutes a counter-example:\n\nState 1: <Initial predicate>\nx = 0\n\n2 states generated, 1 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in "), "{text}");
    std::fs::remove_dir_all(directory).unwrap();
}

// TLC's other workers expand the states the worker enqueued before it adds the state that
// accepts every behavior, so its counts vary from run to run: 6 states in one, 45 in the next.
#[test]
fn declines_an_accepting_node_other_workers_race_past() {
    for (name, limit) in [
        ("small", "x < 9"),
        ("large", "x < 9000"),
        ("endless", "x < 6000"),
    ] {
        let step = if name == "endless" { "x + 1" } else { "x" };
        let spec = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 1\n\
             Next == x' = IF {limit} THEN x + 1 ELSE {step}\nSpec == Init /\\ [][Next]_x\n\
             P == [](x > 1 => [](x > 2))\n====\n"
        );
        for workers in ["1", "4"] {
            let (output, directory) = run_named(
                &format!("accepting-raced-{name}-{workers}"),
                "M",
                (&spec, "SPECIFICATION Spec\nPROPERTY P\n"),
                &["-workers", workers, "-noTE", "M"],
            );
            let text = stdout(&output);
            if workers == "1" {
                assert_eq!(output.status.code(), Some(12), "{name}: {text}");
                assert!(
                    text.contains(
                        "3 states generated, 3 distinct states found, 1 states left on queue."
                    ),
                    "{name}: {text}"
                );
            } else {
                assert_eq!(output.status.code(), Some(1), "{name}: {text}");
                assert!(
                    stderr(&output).contains("a stop several workers race to"),
                    "{name}: {}",
                    stderr(&output)
                );
            }
            std::fs::remove_dir_all(directory).unwrap();
        }
    }
}

// TLC takes the initial states, and levels of one state each, in one order whatever its workers do:
// it printed these counts in each of 16 runs with 2 workers. A level of several states it enqueues
// in any order, so the state that is last on one worker may not be: 3 states a level gave 12 and 10
// states generated, 40 gave 160 and 159.
#[test]
fn reports_an_accepting_node_with_several_workers_only_where_none_can_race() {
    let model = |init: &str, next: &str, last: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == {init}\n\
             Next == {next}\nSpec == Init /\\ [][Next]_<<x, y>>\nLast == {last}\n\
             P == [](Last => []~Last)\n====\n"
        )
    };
    let wide = |count: u32| {
        model(
            &format!("x = 1 /\\ y \\in 1..{count}"),
            "x' = (IF x < 3 THEN x + 1 ELSE 3) /\\ y' = y",
            &format!("x = 3 /\\ y = {count}"),
        )
    };
    let initial = model("x \\in 1..1000 /\\ y = 0", "UNCHANGED <<x, y>>", "x = 1000");
    let chain = model(
        "x = 1 /\\ y = 0",
        "(x < 5 /\\ x' = x + 1 /\\ y' = y) \\/ UNCHANGED <<x, y>>",
        "x = 5",
    );
    for (name, spec, counts) in [
        (
            "initial",
            initial,
            Some("2000 states generated, 1000 distinct states found, 0 "),
        ),
        (
            "chain",
            chain,
            Some("10 states generated, 5 distinct states found, 0 "),
        ),
        ("three", wide(3), None),
        ("forty", wide(40), None),
    ] {
        let (output, directory) = run_named(
            &format!("accepting-order-{name}"),
            "M",
            (&spec, "SPECIFICATION Spec\nPROPERTY P\n"),
            &["-workers", "2", "-noTE", "M"],
        );
        let text = stdout(&output);
        match counts {
            Some(counts) => {
                assert_eq!(
                    output.status.code(),
                    Some(12),
                    "{name}: {}",
                    stderr(&output)
                );
                assert!(text.contains(counts), "{name}: {text}");
            }
            None => assert!(
                stderr(&output).contains("a stop several workers race to"),
                "{name}: {text}{}",
                stderr(&output)
            ),
        }
        std::fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn declines_competing_workers_whose_outdegrees_depend_on_their_schedule() {
    let spec = "---- MODULE M ----\nVARIABLE x\nInit == x \\in {0, 1}\nNext == IF x = 0 THEN x' \\in {2,3,4} ELSE IF x = 1 THEN x' = 2 ELSE x' = x\nLive == <>(x = 5)\n====\n";
    let (output, directory) = run_named(
        "lncheck-off-competing",
        "M",
        (spec, "INIT Init\nNEXT Next\nPROPERTY Live\n"),
        &["-lncheck", "off", "-workers", "3", "-noTE", "M"],
    );
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty(), "{}", stdout(&output));
    assert_eq!(
        stderr(&output),
        "tla-next: not native yet: a temporal search whose workers can race under -lncheck off\n"
    );
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn checks_runtime_invariants_in_simulation_and_dfid() {
    let cases: &[(&str, &[&str], &str)] = &[
        (
            "generate",
            &["-generate", "num=1", "-depth", "5"],
            "State 1: <Init line 4, col 9 to line 4, col 13 of module M>\nx = 0\n\n\
             State 2: <Next line 5, col 9 to line 5, col 39 of module M>\nx = 1\n\n\
             State 3: <Next line 5, col 9 to line 5, col 39 of module M>\nx = 2\n\n\
             The number of states generated: 3\nSimulation using seed 1 and aril 0\n\
             Progress: 3 states checked, 1 traces generated (trace length: mean=0, var(x)=0, sd=0)\n",
        ),
        (
            "dfid",
            &["-dfid", "4"],
            "State 1: \nx = 0\n\nState 2: \nx = 1\n\nState 3: \nx = 2\n\n\
             4 states generated, 3 distinct states found.\n",
        ),
    ];
    for (name, mode, trace) in cases {
        let args = [OPTIONS, mode, &["-inv", "x < 2", "M"]].concat();
        let (output, dir) = run_named(
            &format!("inv-{name}"),
            "M",
            (COUNTER, "INIT Init\nNEXT Next\n"),
            &args,
        );
        std::fs::remove_dir_all(dir).unwrap();
        let text = stdout(&output);
        assert!(output.stderr.is_empty(), "{}", stderr(&output));
        assert_eq!(output.status.code(), Some(12), "{text}");
        let diagnostic = text
            .split_once("Error: Invariant __DebuggerExpr__")
            .unwrap()
            .1;
        let (millis, body) = diagnostic
            .split_once(" is violated.\nError: The behavior up to this point is:\n")
            .unwrap();
        assert!(millis.parse::<u64>().is_ok(), "{millis}");
        assert_eq!(body.split_once("Finished in ").unwrap().0, *trace);
    }
}

#[test]
fn prints_lazy_values_in_views_across_trace_modes() {
    let spec = "---- MODULE Combined ----
EXTENDS Naturals, TLC
VARIABLE n
Init == n = 0
Next == n' = n + 1
V == <<n, SUBSET {n}>>
Inv == n < 2
====
";
    let config = "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\n";
    let init = "<Initial predicate>";
    let next = "<Next line 5, col 9 to line 5, col 18 of module Combined>";
    let cases = [
        (
            "terse-view",
            &[] as &[&str],
            init,
            "<<1, SUBSET {1}>>\n",
            "3 states generated,",
        ),
        (
            "terse-view-diffs",
            &["-difftrace"],
            init,
            "n = 1\n\n",
            "3 states generated,",
        ),
        (
            "terse-view-generate",
            &["-generate", "num=1", "-depth", "3"],
            "<Init line 4, col 9 to line 4, col 13 of module Combined>",
            "<<1, SUBSET {1}>>\n",
            "The number of states generated:",
        ),
    ];
    for (name, mode, initial, middle, summary) in cases {
        let options = [OPTIONS, mode, &["-terse", "-view", "Combined"]].concat();
        let (output, dir) = run_named(name, "Combined", (spec, config), &options);
        std::fs::remove_dir_all(dir).unwrap();
        let text = stdout(&output);
        assert!(output.stderr.is_empty(), "{}", stderr(&output));
        assert_eq!(output.status.code(), Some(12), "{text}");
        let (_, trace) = text
            .split_once("Error: The behavior up to this point is:\n")
            .unwrap();
        assert_eq!(
            trace.split_once(summary).unwrap().0,
            format!(
                "State 1: {initial}\n<<0, SUBSET {{0}}>>\nState 2: {next}\n{middle}State 3: {next}\n<<2, SUBSET {{2}}>>\n"
            )
        );
    }
}

#[test]
fn dumps_the_trace_of_a_runtime_invariant() {
    let (output, directory) = run_named(
        "inv-dump-json",
        "M",
        (COUNTER, "INIT Init\nNEXT Next\n"),
        &[
            OPTIONS,
            &["-inv", "x > 0", "-dumpTrace", "json", "trace", "M"],
        ]
        .concat(),
    );
    assert_eq!(
        output.status.code(),
        Some(12),
        "{}{}",
        stdout(&output),
        stderr(&output)
    );
    assert_eq!(
        std::fs::read(directory.join("trace")).unwrap(),
        br#"{"counterexample":{"action":[],"state":[[1,{"x":0}]]},"vars":["x"]}"#
    );
    std::fs::remove_dir_all(directory).unwrap();
}
