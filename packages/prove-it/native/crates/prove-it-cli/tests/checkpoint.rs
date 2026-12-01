//! `-checkpoint` and `-recover` of the binary's own checkpoint: a run killed after it wrote one
//! goes on from it under `-recover` to the end a run straight through reaches.

mod common;

use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use common::{run, stdout};

const SPEC: &str = "---- MODULE Grid ----
EXTENDS Naturals
CONSTANT N
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == \\/ x < N /\\ x' = x + 1 /\\ UNCHANGED y
        \\/ y < N /\\ y' = y + 1 /\\ UNCHANGED x
        \\/ x = N /\\ y = N /\\ UNCHANGED <<x, y>>
====
";

const CONFIG: &str = "CONSTANT N = 60\nINIT Init\nNEXT Next\n";

// The lines of a run's end that don't depend on when it ran or how it got there.
fn ending(output: &str) -> Vec<&str> {
    output
        .lines()
        .filter(|line| {
            line.starts_with("Model checking completed")
                || line.contains("distinct states found")
                || line.starts_with("The depth of the complete state graph")
        })
        .map(|line| {
            // The generated states, which TLC counts from the recovered ones.
            line.split_once(" states generated, ")
                .map_or(line, |(_, rest)| rest)
        })
        .collect()
}

// The checkpoint directory under `meta` the run made, once it holds a checkpoint.
fn find_checkpoint(meta: &Path) -> Option<String> {
    let entry = std::fs::read_dir(meta).ok()?.flatten().next()?;
    entry
        .path()
        .join("prove-it.chkpt")
        .is_file()
        .then(|| format!("meta/{}", entry.file_name().to_string_lossy()))
}

#[test]
fn recovers_a_killed_run_from_its_checkpoint() {
    let directory =
        std::env::temp_dir().join(format!("prove-it-cli-checkpoint-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).expect("a directory");
    std::fs::write(directory.join("Grid.tla"), SPEC).expect("a spec");
    std::fs::write(directory.join("Grid.cfg"), CONFIG).expect("a configuration");

    let through = stdout(&run(&directory, &["-noTE", "Grid"]));
    let expected = ending(&through);
    assert_eq!(expected.len(), 3, "{through}");

    // A checkpoint as each level starts, and a pause after each, so that the run, of 121 levels,
    // is still going when it is killed.
    let started = Instant::now();
    let mut child = Command::new(env!("CARGO_BIN_EXE_prove-it"))
        .args(["-noTE", "-checkpoint", "1", "-metadir", "meta", "Grid"])
        .env("PROVE_IT_TEST_CHECKPOINT_EVERY_LEVEL", "1")
        .env("PROVE_IT_TEST_CHECKPOINT_PAUSE_MS", "80")
        .current_dir(&directory)
        .stdout(Stdio::piped())
        .spawn()
        .expect("the binary runs");
    let deadline = Instant::now() + Duration::from_secs(60);
    let checkpoint = loop {
        if let Some(checkpoint) = find_checkpoint(&directory.join("meta")) {
            break checkpoint;
        }
        assert!(Instant::now() < deadline, "no checkpoint was written");
        std::thread::sleep(Duration::from_millis(20));
    };
    // Past the two seconds the binary holds its output for (`transaction::HOLD`), so that what
    // it printed streamed before it was killed.
    std::thread::sleep(Duration::from_millis(3500).saturating_sub(started.elapsed()));
    child.kill().expect("the run is killed");
    let killed = stdout(&child.wait_with_output().expect("the killed run's output"));
    assert!(
        !killed.contains("Model checking completed"),
        "the run ended before it was killed:\n{killed}"
    );
    assert!(
        killed.contains(&format!("Checkpointing of run {checkpoint}\n")),
        "{killed}"
    );
    assert!(killed.contains("Checkpointing completed at ("), "{killed}");

    let recovered = stdout(&run(
        &directory,
        &["-noTE", "-recover", &checkpoint, "Grid"],
    ));
    assert!(
        recovered.contains(&format!(
            "Starting recovery from checkpoint {checkpoint}/\n"
        )),
        "{recovered}"
    );
    let queued = recovered
        .lines()
        .find_map(|line| line.strip_prefix("Recovery completed. "))
        .and_then(|rest| rest.split_once(" states examined. "))
        .and_then(|(examined, queued)| {
            let queued = queued.strip_suffix(" states on queue.")?;
            Some((examined.parse::<u64>().ok()?, queued.parse::<u64>().ok()?))
        });
    let Some((examined, queued)) = queued else {
        panic!("no recovery reported:\n{recovered}");
    };
    // The killed run expanded some states and left some.
    assert!(examined > 1 && queued > 0, "{recovered}");
    assert!(
        !recovered.contains("Computing initial states"),
        "{recovered}"
    );
    assert_eq!(ending(&recovered), expected, "{recovered}");
    // A run that finds no error deletes its metadir, checkpoint and all (`ModelChecker.cleanup`).
    assert!(!directory.join(&checkpoint).exists(), "{checkpoint}");
    std::fs::remove_dir_all(&directory).ok();
}
