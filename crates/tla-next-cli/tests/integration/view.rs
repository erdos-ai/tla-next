use crate::common;

const SPEC: &str = r#"---- MODULE V ----
EXTENDS Naturals, TLC
VARIABLES x, y
Init == /\ x = 0 /\ y = 3
Next == /\ x' = x + 1 /\ y' = y
Inv == x < 2
V1 == <<y, x + 1>>
V2 == [a |-> x, b |-> y]
V3 == x + y
V4 == << x, x >>
V5 == LET u == y IN <<u,x>>
VLevel == << x, TLCGet("level") >>
GoodAlias == [n |-> (x + 10)]
ScalarAlias == x + 10
BadNext == /\ x' = IF x = 1 THEN Assert(FALSE, "broken") ELSE x + 1 /\ y' = y
PartialView == x + 1
BadInit == x = 0
InitialInv == x > 0
====
"#;

#[test]
fn prints_the_concrete_view_using_sany_parameter_names_for_matching_tuples() {
    let labelled = [
        "/\\ x = 3\n/\\ y = 1\n",
        "/\\ x = 3\n/\\ y = 2\n",
        "/\\ x = 3\n/\\ y = 3\n",
    ];
    for (case, view, alias, diff, expected) in [
        ("labelled", "V1", "", false, labelled),
        (
            "diff",
            "V1",
            "",
            true,
            [labelled[0], "/\\ x = 1\n", labelled[2]],
        ),
        (
            "record",
            "V2",
            "",
            false,
            [
                "[a |-> 0, b |-> 3]",
                "[a |-> 1, b |-> 3]",
                "[a |-> 2, b |-> 3]",
            ],
        ),
        ("scalar", "V3", "", false, ["3", "4", "5"]),
        (
            "repeated",
            "V4",
            "",
            false,
            ["<<0, 0>>", "<<1, 1>>", "<<2, 2>>"],
        ),
        ("let", "V5", "", false, ["<<3, 0>>", "<<3, 1>>", "<<3, 2>>"]),
        (
            "level",
            "VLevel",
            "",
            false,
            ["<<0, 1>>", "<<1, 2>>", "<<2, 3>>"],
        ),
        (
            "alias-record",
            "V1",
            "ALIAS GoodAlias",
            false,
            ["n = 10\n", "n = 11\n", "n = 12\n"],
        ),
        ("alias-value", "V1", "ALIAS ScalarAlias", false, labelled),
    ] {
        let config = format!("INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW {view}\n{alias}\n");
        let mut args = vec![
            "tlc2.TLC", "-view", "-tool", "-noTE", "-seed", "1", "-fp", "0",
        ];
        if diff {
            args.push("-difftrace");
        }
        args.push("V");
        let (output, dir) = common::run_named(&format!("view-{case}"), "V", (SPEC, &config), &args);
        std::fs::remove_dir_all(dir).unwrap();
        assert_eq!(
            output.status.code(),
            Some(12),
            "{case}: {}",
            common::stdout(&output)
        );
        let text = common::stdout(&output);
        let bodies: Vec<_> = text
            .split("@!@!@STARTMSG 2217:4 @!@!@\n")
            .skip(1)
            .map(|state| {
                state
                    .split_once('\n')
                    .unwrap()
                    .1
                    .split_once("\n@!@!@ENDMSG 2217 @!@!@")
                    .unwrap()
                    .0
            })
            .collect();
        assert_eq!(bodies, expected, "{case}");
    }
}

#[test]
fn projects_an_initial_violation_and_a_failed_expansion() {
    for (case, next, invariant, code, expected) in [
        (
            "initial",
            "Next",
            "InitialInv",
            12,
            "@!@!@STARTMSG 2107:1 @!@!@\nInvariant InitialInv is violated by the initial state:\n/\\ x = 3\n/\\ y = 1\n\n@!@!@ENDMSG 2107 @!@!@\n",
        ),
        (
            "failed",
            "BadNext",
            "Inv",
            75,
            "@!@!@STARTMSG 2217:4 @!@!@\n1: <Initial predicate>\n/\\ x = 3\n/\\ y = 1\n\n@!@!@ENDMSG 2217 @!@!@\n",
        ),
    ] {
        let config = format!("INIT Init\nNEXT {next}\nINVARIANT {invariant}\nVIEW V1\n");
        let (output, dir) = common::run_named(
            &format!("view-{case}"),
            "V",
            (SPEC, &config),
            &["tlc2.TLC", "-view", "-tool", "-noTE", "V"],
        );
        std::fs::remove_dir_all(dir).unwrap();
        assert_eq!(output.status.code(), Some(code));
        assert!(common::stdout(&output).contains(expected));
    }
}

#[test]
fn prints_a_view_that_only_reads_assigned_variables_of_an_incomplete_initial_state() {
    let config = "INIT BadInit\nNEXT Next\nINVARIANT Inv\nVIEW PartialView\n";
    for (case, mode, message) in [
        (
            "bfs",
            &[][..],
            "@!@!@STARTMSG 2102:1 @!@!@\ncurrent state is not a legal state\nWhile working on the initial state:\n1\n@!@!@ENDMSG 2102 @!@!@",
        ),
        (
            "dfid",
            &["-dfid", "2"][..],
            "@!@!@STARTMSG 2106:1 @!@!@\nState is not completely specified by the initial predicate:\n1\n@!@!@ENDMSG 2106 @!@!@",
        ),
        (
            "simulation",
            &["-simulate", "num=1"][..],
            "@!@!@STARTMSG 2106:1 @!@!@\nState is not completely specified by the initial predicate:\n1\n@!@!@ENDMSG 2106 @!@!@",
        ),
    ] {
        let args = [&["tlc2.TLC", "-view", "-tool", "-noTE"], mode, &["V"]].concat();
        let (output, dir) =
            common::run_named(&format!("view-partial-{case}"), "V", (SPEC, config), &args);
        std::fs::remove_dir_all(dir).unwrap();
        assert_eq!(output.status.code(), Some(255));
        assert!(
            common::stdout(&output).contains(message),
            "{case}: {}",
            common::stdout(&output)
        );
    }
}

// Under a VIEW TLC names the properties a lasso violates from the states it rebuilt, asking each
// atom of a nested formula at every position it holds from (`Liveness.findViolatedProperties`).
#[test]
fn names_nested_properties_a_rebuilt_lasso_violates() {
    let (output, directory) = common::run_spec(
        "view-nested-properties",
        r#"---- MODULE Stop ----
EXTENDS Naturals, Sequences
VARIABLES x, log
Init == x = 0 /\ log = <<>>
Step == /\ x' = IF x = 5 THEN 2 ELSE x + 1
        /\ log' = IF Len(log) < 9 THEN Append(log, x) ELSE log
Next == Step
Spec == Init /\ [][Next]_<<x, log>> /\ WF_<<x, log>>(Next)
View == x
Visits(n) == []<>(x = n)
Often == Visits(3) /\ Visits(4) /\ Visits(5)
Leads == [](x = 0 => <>[](x > 1))
Returns == \A n \in 1..5 : Visits(n)
Grows == []<><<x' > x>>_x
Stays == <>[](ENABLED Step /\ x > 2)
====
"#,
        "SPECIFICATION Spec\nVIEW View\nPROPERTIES Often Leads Returns Grows Stays\n",
    );
    let printed = common::stdout(&output);
    std::fs::remove_dir_all(&directory).expect("the directory removed");
    assert!(
        printed.contains("Error: Temporal properties Returns and Stays were violated.\n")
            && printed.contains(
                "Back to state 3: <Step line 5, col 9 to line 6, col 62 of module Stop>\n"
            ),
        "{printed}"
    );
}

// A state's own values are formatted though the ALIAS's record is printed: expanding y sorts the
// records x shares with the later states, which the VIEW leaves as written.
#[test]
fn sorts_what_a_state_behind_an_alias_shares_with_later_ones() {
    let spec = r#"---- MODULE S ----
EXTENDS Integers
VARIABLES n, x, y
Z == [a |-> 1, b |-> 1]
Init == n = 0 /\ x = [i \in 1..2 |-> [b |-> i, a |-> 2]] /\ y = 0
Next == n' = n + 1 /\ x' = x /\ y' = IF n = 1 THEN SUBSET {<<1, x>>, <<2, x>>, <<3, x>>} ELSE 0
V == n
A == [n |-> n, x |-> IF n < 3 THEN 0 ELSE x]
Inv == n < 4
====
"#;
    let config = "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\nALIAS A\n";
    let args = ["tlc2.TLC", "-noTE", "S"];
    let (output, dir) = common::run_named("view-shared", "S", (spec, config), &args);
    std::fs::remove_dir_all(dir).unwrap();
    let text = common::stdout(&output);
    let printed: Vec<_> = text
        .lines()
        .filter_map(|line| line.strip_prefix("/\\ x = "))
        .collect();
    let sorted = "<<[a |-> 2, b |-> 1], [a |-> 2, b |-> 2]>>";
    assert_eq!(printed, ["0", "0", "0", sorted, sorted], "{text}");
}
