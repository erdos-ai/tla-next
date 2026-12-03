//! The distributed search finds the states the one-process search finds, in the same order with
//! the same parents and counts, whatever the workers and shards and whichever of them is lost.

use std::process::Command;

fn run(arguments: &[&str]) -> (String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_distributed"))
        .args(arguments)
        .output()
        .expect("the binary runs");
    let stderr = String::from_utf8(output.stderr).expect("text");
    assert!(output.status.success(), "{arguments:?}: {stderr}");
    (String::from_utf8(output.stdout).expect("text"), stderr)
}

const MODEL: [&str; 5] = ["--counters", "6", "--limit", "3", "--log"];

fn checked(options: &[&str]) -> (String, String) {
    run(&[&["check"], &MODEL[..], options].concat())
}

fn reference() -> String {
    let (log, _) = run(&[&["local"], &MODEL[..]].concat());
    assert!(
        log.lines().count() > 1000,
        "the model is too small to share"
    );
    log
}

#[test]
fn matches_the_local_search_at_any_split() {
    let reference = reference();
    for (workers, shards, length) in [
        ("1", "1", "64"),
        ("3", "4", "7"),
        ("4", "8", "1"),
        ("0", "2", "64"),
    ] {
        let (log, _) = checked(&["--workers", workers, "--shards", shards, "--run", length]);
        assert_eq!(
            log, reference,
            "{workers} workers, {shards} shards, runs of {length}"
        );
    }
}

#[test]
fn repeats_the_runs_of_a_lost_worker() {
    let (log, notes) = checked(&["--workers", "3", "--run", "5", "--kill-worker-at", "6"]);
    assert!(notes.contains("connection lost at level 6"), "{notes}");
    assert_eq!(log, reference());
}

// A lost worker's run can reach another worker after it answered later runs, whose states it
// must then send again rather than take for returned.
#[test]
fn keeps_the_first_parent_when_a_run_comes_late() {
    let reference = reference();
    for level in ["2", "3", "4", "5", "7", "8"] {
        let (log, _) = checked(&["--workers", "3", "--run", "3", "--kill-worker-at", level]);
        assert_eq!(log, reference, "a worker lost at level {level}");
    }
}

#[test]
fn expands_alone_once_every_worker_is_lost() {
    let (log, notes) = checked(&["--workers", "1", "--run", "5", "--kill-worker-at", "4"]);
    assert!(notes.contains("connection lost at level 4"), "{notes}");
    assert_eq!(log, reference());
}

#[test]
fn rebuilds_the_ranges_of_a_lost_shard() {
    let (log, notes) = checked(&["--shards", "4", "--kill-shard-at", "6"]);
    assert!(notes.contains("fingerprints rebuilt on shard"), "{notes}");
    assert_eq!(log, reference());
}

#[test]
fn rebuilds_shard_after_shard() {
    let (first, _) = checked(&["--shards", "4", "--kill-shard-at", "5"]);
    assert_eq!(first, reference());
    let (log, notes) = checked(&[
        "--shards",
        "2",
        "--workers",
        "2",
        "--kill-worker-at",
        "7",
        "--kill-shard-at",
        "7",
    ]);
    assert!(notes.contains("connection lost at level 7"), "{notes}");
    assert!(notes.contains("fingerprints rebuilt on shard"), "{notes}");
    assert_eq!(log, reference());
}
