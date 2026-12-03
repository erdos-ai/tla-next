//! `-maxSetSize`: a bound past TLC's default changes no value TLC builds, only where it throws, so
//! a run that never reaches the default bound checks as it does without the option, and one that
//! reaches it declines.

use crate::common;

const CONFIG: &str = "INIT Init\nNEXT Next\n";

fn spec(size: u32) -> String {
    format!(
        "---- MODULE Stop ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = {{i + 1 : i \\in 1..{size}}}\nNext == UNCHANGED x\n====\n"
    )
}

// What TLC prints apart from the run's process, paths and times.
fn untimed(output: &std::process::Output) -> Vec<String> {
    common::stdout(output)
        .lines()
        .filter(|line| {
            !line.contains("[pid: ")
                && !line.starts_with("Parsing file ")
                && !line.contains(" at ")
                && !line.starts_with("Starting... (")
                && !line.starts_with("Finished in")
        })
        .map(String::from)
        .collect()
}

#[test]
fn checks_under_a_larger_bound_as_tlc_at_the_default() {
    let (plain, _) = common::run_spec("max-set-size-plain", &spec(10), CONFIG);
    let (raised, _) = common::run_spec_with(
        "max-set-size-raised",
        &spec(10),
        CONFIG,
        &["-maxSetSize", "2000000"],
    );
    assert_eq!(plain.status.code(), Some(0), "{}", common::stdout(&plain));
    assert_eq!(raised.status.code(), Some(0), "{}", common::stderr(&raised));
    assert_eq!(untimed(&raised), untimed(&plain));
}

#[test]
fn declines_a_set_past_the_default_bound_under_a_larger_one() {
    let (raised, _) = common::run_spec_with(
        "max-set-size-past",
        &spec(1_000_001),
        CONFIG,
        &["-maxSetSize", "2000000"],
    );
    assert!(
        common::stderr(&raised).contains(
            "tla-next: not native yet: unsupported: a set past TLC's default bound under a larger -maxSetSize"
        ),
        "{}",
        common::stderr(&raised)
    );
    assert!(!common::stdout(&raised).contains("too many elements"));
    // At the default bound TLC fails as it builds the set.
    let (default, _) = common::run_spec_with(
        "max-set-size-default",
        &spec(1_000_001),
        CONFIG,
        &["-maxSetSize", "1000000"],
    );
    assert!(
        common::stdout(&default)
            .contains("Error: Attempted to construct a set with too many elements (>1000000)."),
        "{}",
        common::stdout(&default)
    );
}
