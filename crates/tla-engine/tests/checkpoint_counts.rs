//! A search recovered from a checkpoint reads TLC's counts as one run through does.

use std::time::Duration;

use tla_engine::checkpoint::{CheckpointTo, file_in};
use tla_engine::search::{Reporter, SearchOutcome, Settings, search};
use tla_engine::spill::SpillTo;
use tla_front::model::{ModelOptions, lower_model};

struct Quiet;

impl Reporter for Quiet {
    fn initial_states_started(&mut self) {}
    fn initial_states_progress(&mut self, _count: u64) {}
    fn initial_states(&mut self, _generated: u64, _distinct: u64) {}
    fn progress(&mut self, _generated: u64, _distinct: u64, _queued: u64, _depth: u64) {}
    fn print(&mut self, _store: &tla_values::Store, _prints: &tla_engine::Prints) {}
}

// A successor that names how many distinct states the search has found: a stale count names one
// found already, and the recovered search finds one state fewer.
const SPEC: &str = "---- MODULE Distinct ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 30 /\\ x' \\in {x + 1, x + 2, 100 + TLCGet(\"distinct\")}
====
";

fn lower(directory: &std::path::Path) -> tla_ir::Ir {
    let path = directory.join("Distinct.tla");
    std::fs::write(&path, SPEC).expect("the spec");
    let options = ModelOptions {
        libraries: &[],
        version: None,
        is_warning_enabled: true,
        is_spec_described: false,
        random_seed: 0,
        root_extendees: &[],
    };
    let bytes = lower_model(&path, "INIT Init\nNEXT Next\n", &options).expect("the spec lowers");
    let mut ir = tla_ir::decode(&bytes).expect("an IR that decodes");
    ir.model.check_deadlock = false;
    ir
}

// The distinct states and the depth: TLC counts the recovered states as generated
// (`ModelChecker.recover`), so a recovered search generates fewer.
fn counts(outcome: &SearchOutcome) -> (u64, u64) {
    match outcome {
        SearchOutcome::Complete { counts, .. } => (counts.distinct, counts.depth),
        SearchOutcome::Declined(reason) => panic!("declined: {reason}"),
        _ => panic!("the search doesn't complete"),
    }
}

#[test]
fn recovers_to_the_distinct_count_tlcget_reads() {
    let directory =
        std::env::temp_dir().join(format!("tla-next-checkpoint-counts-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let ir = lower(&directory);
    let run =
        |settings: &Settings| tla_engine::on_nesting_stack(|| search(&ir, settings, &mut Quiet));
    let through = run(&Settings::default());
    let (distinct, _) = counts(&through);
    let saved = directory.join("checkpoint");
    std::fs::create_dir_all(&saved).expect("a checkpoint directory");
    let checkpoint = |spill| {
        let stopped = run(&Settings {
            stop_at: Some(distinct as usize / 3),
            spill,
            checkpoint: Some(CheckpointTo {
                directory: saved.clone(),
                every: Duration::ZERO,
                settings: Default::default(),
            }),
            ..Settings::default()
        });
        assert!(!matches!(stopped, SearchOutcome::Complete { .. }));
        std::fs::read(file_in(&saved)).expect("the checkpoint")
    };
    let memory = checkpoint(None);
    std::fs::remove_file(file_in(&saved)).expect("removed");
    let spilled = checkpoint(Some(SpillTo {
        directory: saved.clone(),
        states: Some(2),
    }));
    assert_eq!(spilled, memory);
    let recovered = run(&Settings {
        recover: Some(saved),
        ..Settings::default()
    });
    assert_eq!(counts(&recovered), counts(&through));
    std::fs::remove_dir_all(&directory).ok();
}
