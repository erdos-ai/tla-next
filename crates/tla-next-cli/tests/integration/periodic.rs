//! The size TLC reports of the behavior graphs as it checks the temporal properties part way
//! through the search and at its end, against TLC built at d8fb231.

use std::process::{Command, Output};

// A grid the search finds a diagonal at a time, with a property whose tableau keeps a node for
// every state, one without a tableau, and one whose tableau has a node for the initial state only.
const GRID: &str = "---- MODULE Grid ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == \\/ x' = (x + 1) % 30 /\\ UNCHANGED y
        \\/ y' = (y + 1) % 30 /\\ UNCHANGED x
Spec == Init /\\ [][Next]_<<x, y>> /\\ WF_<<x, y>>(Next)
Tableau == <>(x = 29 \\/ y = 29)
Plain == []<>(x >= 0)
Initial == <>(x # 0 \\/ y # 0)
====
";

// Checks the grid's properties after `at` states are expanded, on `threads` threads, and returns
// the line TLC prints as it starts the check, up to its time.
fn check_grid(name: &str, properties: &str, at: usize, threads: usize) -> String {
    let directory = std::env::temp_dir().join(format!(
        "tla-next-cli-liveness-{name}-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&directory).expect("a directory");
    let config = format!("SPECIFICATION Spec\nPROPERTY {properties}\nCHECK_DEADLOCK FALSE\n");
    for (file, contents) in [("Grid.tla", GRID), ("Grid.cfg", &config)] {
        std::fs::write(directory.join(file), contents).expect("a file");
    }
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["-workers", "4", "-noTE", "Grid"])
        .current_dir(&directory)
        .env("TLA_NEXT_TEST_LIVE_CHECK_AT", at.to_string())
        .env("TLA_NEXT_WORKERS", threads.to_string())
        .env("TLA_NEXT_SHARED_LEVEL", "1")
        .output()
        .expect("the binary runs");
    std::fs::remove_dir_all(directory).expect("removed");
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    text.lines()
        .find(|line| line.contains("for the current state space"))
        .and_then(|line| line.split(" at (").next())
        .unwrap_or_else(|| panic!("a check part way through the search: {text}"))
        .to_owned()
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn current(branches: &str, states: usize) -> String {
    format!(
        "Checking {branches}temporal properties for the current state space with {states} total distinct states"
    )
}

#[test]
fn counts_the_behavior_graphs_states_as_tlc_does_part_way_through_the_search() {
    // After 50 states, the first 45 of diagonals 0 to 8 and 5 of the 10 of diagonal 9, the search
    // has found 61, which are queued as far as the 11 of diagonal 10 that the 5 reached. TLC
    // counts the states its behavior graphs have a key for (AbstractDiskGraph#size), summed over
    // the branches (LiveCheck.check0): with a tableau, the states expanded and those with a node
    // recorded, such as every successor here; without one, the states expanded; and where only
    // the initial state is consistent with the tableau, the states expanded.
    assert_eq!(check_grid("tableau", "Tableau", 50, 1), current("", 61));
    assert_eq!(check_grid("plain", "Plain", 50, 1), current("", 50));
    assert_eq!(check_grid("initial", "Initial", 50, 1), current("", 50));
    assert_eq!(
        check_grid("two", "Tableau Plain", 50, 1),
        current("2 branches of ", 111)
    );
    assert_eq!(
        check_grid("three", "Tableau Plain Initial", 50, 1),
        current("3 branches of ", 161)
    );
    // On threads, which build the branches' graphs apart.
    assert_eq!(check_grid("shared", "Tableau", 50, 4), current("", 61));
    assert_eq!(
        check_grid("shared-three", "Tableau Plain Initial", 50, 4),
        current("3 branches of ", 161)
    );
}

#[test]
fn counts_the_successor_left_on_the_queue_of_a_chain() {
    // TLC's count is the distinct states found, the one queued among them.
    let spec = "---- MODULE Chain ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 100 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nLive == <>(x = 100)\n====\n";
    let directory = std::env::temp_dir().join(format!(
        "tla-next-cli-liveness-chain-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&directory).expect("a directory");
    for (file, contents) in [
        ("Chain.tla", spec),
        (
            "Chain.cfg",
            "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
        ),
    ] {
        std::fs::write(directory.join(file), contents).expect("a file");
    }
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["-workers", "1", "-nowarning", "-noTE", "Chain"])
        .current_dir(&directory)
        .env("TLA_NEXT_TEST_LIVE_CHECK_AT", "10")
        .output()
        .expect("the binary runs");
    std::fs::remove_dir_all(directory).expect("removed");
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert!(
        text.contains(&format!("{} at (", current("", 11))),
        "{text}"
    );
    assert!(
        text.contains("Checking temporal properties for the complete state space with 101 total distinct states at ("),
        "{text}"
    );
}

#[test]
fn checks_periodic_and_final_liveness_with_spilled_graphs() {
    let spec = r#"---- MODULE Cycle ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x' = (x + 1) % 20
        \/ x = 5 /\ x' = 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Pass == []<>(x = 5)
Miss == []<>(x = 0)
====
"#;
    let directory =
        std::env::temp_dir().join(format!("tla-next-cli-spilled-cycle-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    std::fs::write(directory.join("Cycle.tla"), spec).expect("a spec");
    for (property, exit) in [("Pass", 0), ("Miss", 13)] {
        std::fs::write(
            directory.join("Cycle.cfg"),
            format!("SPECIFICATION Spec\nPROPERTY {property}\n"),
        )
        .expect("a configuration");
        for mode in ["default", "final"] {
            let run = |threshold| {
                let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
                    .args(["-workers", "1", "-fp", "0", "-seed", "0"])
                    .args(["-nowarning", "-noTE", "-lncheck", mode, "Cycle"])
                    .current_dir(&directory)
                    .env("TLA_NEXT_TEST_LIVE_CHECK_AT", "8")
                    .env("TLA_NEXT_SPILL_AT", threshold)
                    .output()
                    .expect("the binary runs");
                let text = stdout(&output);
                assert_eq!(output.status.code(), Some(exit), "{text}");
                assert_eq!(
                    text.contains("current state space"),
                    mode == "default",
                    "{text}"
                );
                assert_eq!(
                    text.contains("complete state space"),
                    mode == "final" || exit == 0,
                    "{text}"
                );
                let checks = text
                    .lines()
                    .filter(|line| line.starts_with("Checking "))
                    .map(|line| line.split_once(" at (").expect("the check's time").0)
                    .collect::<Vec<_>>()
                    .join("\n");
                let trace = if exit == 13 {
                    let (_, violation) = text
                        .split_once("Error: Temporal property Miss was violated.")
                        .expect("violated property");
                    let (trace, _) = violation
                        .split_once("Finished checking temporal properties")
                        .expect("completed liveness check");
                    assert!(trace.contains("Back to state 4: "), "{text}");
                    trace.to_owned()
                } else {
                    assert!(
                        text.contains("Model checking completed. No error has been found."),
                        "{text}"
                    );
                    String::new()
                };
                (checks, trace, output.stderr)
            };
            let memory = run("1000");
            for threshold in ["1", "6"] {
                assert_eq!(
                    run(threshold),
                    memory,
                    "{property}, {mode}, spill after {threshold}"
                );
            }
        }
    }
    std::fs::remove_dir_all(directory).expect("removed");
}
