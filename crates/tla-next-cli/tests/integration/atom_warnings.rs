//! Warnings the liveness checker's atoms raise as TLC evaluates them on the states and steps of
//! the behavior graph, by which evaluation raises them: a state predicate of the property, an
//! action of the fairness that is no disjunct of Next, one Next reaches only past a guard, one no
//! step ever takes, one outside the bound Next draws from, an UNCHANGED in an ENABLED, and those
//! the search raised first, before an invariant fails in one case. In another nothing warns.
//! Full outputs were recorded with TLC d8fb231 and JDK 21.0.13+9.

use std::path::Path;
use std::process::Command;

use crate::common::fixed;

const CASES: [&str; 9] = [
    "action-never-enabled",
    "action-outside-next",
    "disjunct-outside-the-bound",
    "enabled-unchanged",
    "invariant-after-a-warning",
    "next-warns",
    "nothing-warns",
    "piece-under-a-guard",
    "property-warns",
];

fn without_times(text: &str) -> String {
    fixed(text)
        .lines()
        .filter(|line| !line.starts_with("Progress("))
        .map(|line| {
            if line.contains("temporal properties") {
                line.split(" at ").next().unwrap_or(line)
            } else {
                line
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn prints_the_warnings_of_liveness_atoms_as_tlc_does() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/atom-warnings");
    for case in CASES {
        let fixture = fixtures.join(case);
        let expected = std::fs::read_to_string(fixture.join("tlc.txt")).expect("TLC's output");
        for threads in ["1", "4"] {
            let metadata = std::env::temp_dir().join(format!(
                "tla-next-atom-warnings-{case}-{threads}-{}",
                std::process::id()
            ));
            let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
                .args([
                    "-workers", "1", "-fp", "0", "-seed", "4", "-lncheck", "final",
                ])
                .args(["-noGenerateSpecTE", "-config", "M.cfg", "-metadir"])
                .arg(&metadata)
                .arg("M.tla")
                .current_dir(&fixture)
                .env("TLA_NEXT_WORKERS", threads)
                .env("TLA_NEXT_SHARED_LEVEL", "1")
                .output()
                .expect("the binary runs");
            let text = String::from_utf8_lossy(&output.stdout);
            let exit = if case == "invariant-after-a-warning" {
                12
            } else {
                0
            };
            assert_eq!(output.status.code(), Some(exit), "{case}: {text}");
            assert_eq!(
                without_times(&text),
                without_times(&expected),
                "{case} on {threads} threads"
            );
            let _ = std::fs::remove_dir_all(metadata);
        }
    }
}
