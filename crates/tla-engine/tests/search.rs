//! The search on the golden IRs of `tests/conformance/ir`, against TLC's recorded outcomes in
//! `tests/conformance/expected.json`: the counts of a model it completes, or where it stops. The
//! models are the small ones, which a debug build searches in a moment.

use std::time::Duration;

use tla_engine::checkpoint::{self, CheckpointTo};
use tla_engine::search::{Reporter, SearchOutcome, Settings, search};
use tla_engine::spill::SpillTo;

struct Quiet;

impl Reporter for Quiet {
    fn initial_states_started(&mut self) {}
    fn initial_states_progress(&mut self, _count: u64) {}
    fn initial_states(&mut self, _generated: u64, _distinct: u64) {}
    fn progress(&mut self, _generated: u64, _distinct: u64, _queued: u64, _depth: u64) {}
    fn print(&mut self, _store: &tla_values::Store, _prints: &tla_engine::Prints) {}
}

fn run(path: &str, settings: &Settings) -> SearchOutcome {
    run_reported(path, settings, &mut Quiet)
}

fn run_reported(
    path: &str,
    settings: &Settings,
    reporter: &mut (impl Reporter + Send),
) -> SearchOutcome {
    let bytes = std::fs::read(format!(
        "{}/../../tests/conformance/ir/{path}.ir",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("a golden IR");
    let ir = tla_ir::decode(&bytes).expect("an IR that decodes");
    tla_engine::on_nesting_stack(|| search(&ir, settings, reporter))
}

// What a search found: its generated and distinct counts and depth, or where it stopped.
fn describe(outcome: &SearchOutcome) -> String {
    match outcome {
        SearchOutcome::Declined(reason) => format!("declined: {reason}"),
        SearchOutcome::DfidAssumptionRegisterFailure { .. }
        | SearchOutcome::DfidInitialRegisterFailure { .. } => {
            "DFID initial register failure".into()
        }
        SearchOutcome::DfidInitialIncomplete { .. } => "DFID incomplete initial state".into(),
        SearchOutcome::DfidIncomplete { .. } => "DFID incomplete successor".into(),
        SearchOutcome::DfidActionFailure(_) => "DFID action failure".into(),
        SearchOutcome::DfidInitialInvariantFailure(_) => "DFID initial invariant failure".into(),
        SearchOutcome::DfidInitialFailure(_) => "DFID initial failure".into(),
        SearchOutcome::DfidInvariantFailure(_) => "DFID invariant failure".into(),
        SearchOutcome::DfidNextFailure(_) => "DFID next-state failure".into(),
        SearchOutcome::DfidViolation(_) => "DFID violation".into(),
        SearchOutcome::DfidUnsupported { multiple_workers } => {
            format!("unsupported DFID: {multiple_workers}")
        }
        SearchOutcome::DfidLimited {
            generated,
            distinct,
        } => format!("DFID limit: {generated} generated, {distinct} distinct"),
        SearchOutcome::AssumptionViolated { name } => format!("assumption {name} is false"),
        SearchOutcome::ConfigError { message } => format!("configuration error: {message}"),
        SearchOutcome::StartupException { message } => format!("exception: {message}"),
        SearchOutcome::SubstituteTooDeep(position) => format!("recursive substitute {position}"),
        SearchOutcome::AssumptionFailed { position, .. } => {
            format!("assumption {position} failed to evaluate")
        }
        SearchOutcome::Invariant(reason) => format!("invariant: {reason}"),
        SearchOutcome::Complete { counts, .. } => format!(
            "complete: {} generated, {} distinct, depth {}",
            counts.generated, counts.distinct, counts.depth
        ),
        SearchOutcome::Stopped {
            reason, checkpoint, ..
        } => format!(
            "stopped: {reason} before state {}",
            checkpoint
                .as_ref()
                .map_or(-1, |checkpoint| checkpoint.expanding as i64)
        ),
    }
}

#[test]
fn completes_with_tlc_counts() {
    let models = [
        (
            "examples/specifications/transaction_commit/TCommit",
            94,
            34,
            7,
        ),
        (
            "examples/specifications/transaction_commit/2PCwithBTM",
            5841,
            1245,
            15,
        ),
        (
            "examples/specifications/byihive/VoucherRedeem",
            26848,
            4199,
            11,
        ),
        (
            "tlc/tlatools/org.lamport.tlatools/test-model/suite/test37",
            2,
            1,
            1,
        ),
        (
            "tlc/tlatools/org.lamport.tlatools/test-model/suite/test61",
            6,
            5,
            5,
        ),
        ("spectacle/specs/with_state_graphs/simple_folds", 6, 3, 1),
        // A graph drawn at random at startup, from the seed the IR carries.
        (
            "tlc/tlatools/org.lamport.tlatools/test-model/Github648",
            1332,
            36,
            1,
        ),
    ];
    for (path, generated, distinct, depth) in models {
        assert_eq!(
            describe(&run(path, &Settings::default())),
            format!("complete: {generated} generated, {distinct} distinct, depth {depth}"),
            "{path}"
        );
    }
}

// What a search reported of TLC's startup and of the search after it, in order.
#[derive(Default)]
struct Recorded(Vec<String>);

impl Reporter for Recorded {
    fn initial_states_started(&mut self) {
        self.0.push("initial states".into());
    }
    fn initial_states_progress(&mut self, _count: u64) {}
    fn initial_states(&mut self, _generated: u64, _distinct: u64) {}
    fn progress(&mut self, _generated: u64, _distinct: u64, _queued: u64, _depth: u64) {}
    fn print(&mut self, store: &tla_values::Store, prints: &tla_engine::Prints) {
        self.0
            .push(format!("print {}", format_values(store, &prints.values)));
    }
    fn startup_print(&mut self, store: &tla_values::Store, prints: &tla_engine::Prints) {
        self.0
            .push(format!("startup {}", format_values(store, &prints.values)));
    }
    fn startup_done(&mut self) {
        self.0.push("startup done".into());
    }
}

fn format_values(store: &tla_values::Store, values: &[tla_values::Id]) -> String {
    values
        .iter()
        .map(|&value| tla_values::print::format_value(store, value).expect("printable"))
        .collect::<Vec<_>>()
        .join("  ")
}

// TLC's Euclid prints from its assumptions, which TLC checks after it prints what it prints
// itself, and before it computes the initial states.
#[test]
fn prints_what_the_assumptions_print_after_the_constant_definitions() {
    let bytes = std::fs::read(format!(
        "{}/../../tests/conformance/ir/tlc/tlatools/org.lamport.tlatools/test-model/pcal/Euclid.ir",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("a golden IR");
    let ir = tla_ir::decode(&bytes).expect("an IR that decodes");
    let mut recorded = Recorded::default();
    let outcome = tla_engine::on_nesting_stack(|| search(&ir, &Settings::default(), &mut recorded));
    assert_eq!(
        describe(&outcome),
        "complete: 6752 generated, 6352 distinct, depth 42"
    );
    assert_eq!(
        recorded.0,
        [
            "startup done",
            "startup <<\"Testing Euclid's algorithm on all numbers between 1 and \", 20>>  TRUE",
            "startup \"Most time spent evaluating naive definition of GCD for test\"  TRUE",
            "initial states",
        ]
    );
}

#[test]
fn stops_where_tlc_finds_deadlock() {
    for path in [
        "tlc/tlatools/org.lamport.tlatools/test-model/TLCGetLevel",
        "kafka/transactions/diary/01_InitPidRequest/tlaplus/kafka_transactions",
    ] {
        let outcome = describe(&run(path, &Settings::default()));
        assert!(
            outcome.starts_with("stopped: deadlock before state "),
            "{path}: {outcome}"
        );
    }
}

// With temporal properties, a search hands over its graph and the answers to each atom the
// liveness checker asks about, for every state and step, but the steps of an action from a state
// where the ENABLED of its fairness is false, which the checker doesn't ask about.
#[test]
fn records_the_graph_and_answers_the_atoms() {
    let path = "examples/specifications/ReadersWriters/MC";
    let bytes = std::fs::read(format!(
        "{}/../../tests/conformance/ir/{path}.ir",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("a golden IR");
    let atoms = tla_ir::decode(&bytes).expect("an IR").model.atoms;
    let outcome = run(
        path,
        &Settings {
            is_live_checked: true,
            ..Settings::default()
        },
    );
    let SearchOutcome::Complete {
        counts,
        checkpoint: Some(checkpoint),
        ..
    } = outcome
    else {
        panic!("ReadersWriters didn't complete with a graph");
    };
    let graph = checkpoint.graph.expect("a graph");
    assert_eq!(graph.expanded, counts.distinct);
    assert_eq!(
        graph.edges.len() as u64,
        counts.generated - counts.initial_generated
    );
    assert_eq!(
        graph
            .successor_counts
            .iter()
            .map(|&count| u64::from(count))
            .sum::<u64>(),
        graph.edges.len() as u64
    );
    assert!(graph.is_enabled_exact);
    assert!(graph.labels.is_some());
    assert_eq!(graph.tables.len(), atoms.len());
    let mut skipped = 0;
    for (table, atom) in graph.tables.iter().zip(&atoms) {
        assert_eq!(table.unknown, None);
        let tla_ir::AtomKind::Action {
            enabled: Some(enabled),
            ..
        } = atom.kind
        else {
            assert!(table.answers.iter().all(|&answer| answer < 2));
            continue;
        };
        let enabled = &graph.tables[enabled as usize].answers;
        let edge_count = graph.edges.len();
        for (index, &is_enabled) in enabled.iter().enumerate().take(graph.expanded as usize) {
            let start = graph.edge_offsets[index] as usize;
            let end = graph.edge_offsets[index + 1] as usize;
            let steps = (start..end).chain([edge_count + index]);
            for answer in steps.map(|step| table.answers[step]) {
                assert_eq!(answer == 2, is_enabled == 0);
                skipped += usize::from(answer == 2);
            }
        }
    }
    assert!(skipped > 0);
    assert!(graph.tables.iter().any(|table| table.is_from_steps));
}

// Where one of TLC's actions doesn't compile, the search walks the next-state relation unlabelled
// and runs ENABLED, finding what the labelled search finds.
#[test]
fn walks_the_next_state_relation_where_an_action_doesnt_compile() {
    let bytes = std::fs::read(format!(
        "{}/../../tests/conformance/ir/examples/specifications/ReadersWriters/MC.ir",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("a golden IR");
    let ir = tla_ir::decode(&bytes).expect("an IR");
    assert!(ir.model.is_labelled);
    let mut broken = ir.clone();
    // A scope whose value the IR can't hold, which the TypeScript engine reads and this one
    // declines.
    let name = broken.scopes.first().map_or(0, |scope| scope.name);
    broken.scopes.push(tla_ir::Scope {
        parent: None,
        name,
        binding: tla_ir::ScopeBinding::Value(None),
    });
    let scope = Some((broken.scopes.len() - 1) as tla_ir::Index);
    broken.model.actions.last_mut().expect("an action").scope = scope;
    let settings = Settings {
        is_live_checked: true,
        ..Settings::default()
    };
    let graphs = [&ir, &broken].map(|ir| {
        let outcome = tla_engine::on_nesting_stack(|| search(ir, &settings, &mut Quiet));
        let SearchOutcome::Complete {
            counts,
            checkpoint: Some(checkpoint),
            ..
        } = outcome
        else {
            panic!("ReadersWriters didn't complete with a graph");
        };
        (counts, checkpoint.graph.expect("a graph"))
    });
    let [(counts, labelled), (broken_counts, unlabelled)] = graphs;
    assert!(labelled.labels.is_some());
    assert!(unlabelled.labels.is_none());
    assert_eq!(
        (broken_counts.generated, broken_counts.distinct),
        (counts.generated, counts.distinct)
    );
    assert_eq!(unlabelled.edges, labelled.edges);
    for (table, broken_table) in labelled.tables.iter().zip(&unlabelled.tables) {
        assert_eq!(broken_table.answers, table.answers);
    }
}

#[test]
fn stops_where_asked_with_the_states_before() {
    let settings = Settings {
        stop_at: Some(10),
        ..Settings::default()
    };
    let outcome = run(
        "examples/specifications/transaction_commit/TCommit",
        &settings,
    );
    let SearchOutcome::Stopped {
        reason,
        checkpoint: Some(checkpoint),
        ..
    } = outcome
    else {
        panic!("TCommit didn't stop");
    };
    assert_eq!(reason, "stopped where TLA_NEXT_STOP_AT asked");
    assert_eq!(checkpoint.expanding, 10);
    assert_eq!(checkpoint.parents.len() as u64, checkpoint.count);
    // TCommit has one variable.
    assert_eq!(checkpoint.states.states.len() as u64, checkpoint.count);
    assert!(checkpoint.count > 10);
}

#[test]
fn finds_no_fingerprint_collision() {
    let settings = Settings {
        is_fingerprint_verified: true,
        ..Settings::default()
    };
    let SearchOutcome::Complete { collisions, .. } =
        run("examples/specifications/byihive/VoucherRedeem", &settings)
    else {
        panic!("VoucherRedeem didn't complete");
    };
    assert_eq!(collisions, 0);
}

// What a search found and wrote to its state log, with its counts and where it stopped.
fn search_on_threads(
    path: &str,
    threads: usize,
    stop_at: Option<usize>,
    is_fingerprint_verified: bool,
) -> (String, String) {
    search_logged(
        path,
        &format!("{threads}-{stop_at:?}-{is_fingerprint_verified}"),
        Settings {
            threads,
            minimum_shared_level: 1,
            stop_at,
            is_fingerprint_verified,
            ..Settings::default()
        },
    )
}

fn search_logged(path: &str, name: &str, settings: Settings) -> (String, String) {
    let log = std::env::temp_dir().join(format!(
        "tla-next-{}-{name}-{}.ndjson",
        std::process::id(),
        path.replace('/', "-")
    ));
    let settings = Settings {
        state_log: Some(log.to_string_lossy().into_owned()),
        ..settings
    };
    let outcome = run(path, &settings);
    let traced = |violation: &Option<Box<tla_engine::search::Violation>>| {
        violation.as_ref().map_or_else(String::new, |violation| {
            let counts = &violation.counts;
            format!(
                "{:?} {:?} {:?}",
                violation.states,
                violation.labels,
                [
                    counts.generated,
                    counts.distinct,
                    counts.queued,
                    counts.depth
                ]
            )
        })
    };
    let found = match &outcome {
        SearchOutcome::Complete {
            counts,
            fingerprints,
            collisions,
            liveness,
            lasso_actions,
            violation,
            ..
        } => format!(
            "{counts:?} {fingerprints:?} {collisions} {liveness:?} {lasso_actions:?} {}",
            traced(violation)
        ),
        SearchOutcome::Stopped {
            reason,
            checkpoint,
            collisions,
            violation,
        } => format!(
            "{reason} {collisions} {} {:?}",
            traced(violation),
            checkpoint.as_ref().map(|checkpoint| (
                checkpoint.expanding,
                checkpoint.count,
                checkpoint.generated,
                checkpoint.initial_generated,
                checkpoint.out_degrees,
                &checkpoint.parents,
                &checkpoint.states.states,
                checkpoint.keys.as_ref().map(|keys| &keys.0.states),
                checkpoint.graph.as_ref().map(|graph| (
                    graph.expanded,
                    &graph.successor_counts,
                    &graph.new_counts,
                    &graph.edge_offsets,
                    &graph.edges,
                    &graph.labels,
                    &graph.initial_counts,
                    graph.is_enabled_exact,
                    graph
                        .tables
                        .iter()
                        .map(|table| &table.answers)
                        .collect::<Vec<_>>(),
                )),
            ))
        ),
        other => describe(other),
    };
    let written = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    (found, written)
}

#[test]
fn shares_the_unexpanded_initial_states_after_a_costly_first_parent() {
    struct Progress(Vec<[u64; 4]>);

    impl Reporter for Progress {
        fn initial_states_started(&mut self) {}
        fn initial_states_progress(&mut self, _: u64) {}
        fn initial_states(&mut self, _: u64, _: u64) {}
        fn print(&mut self, _: &tla_values::Store, _: &tla_engine::Prints) {}
        fn progress(&mut self, generated: u64, distinct: u64, queued: u64, depth: u64) {
            self.0.push([generated, distinct, queued, depth]);
        }
        fn is_cancelled(&self) -> bool {
            std::thread::sleep(Duration::from_millis(10));
            false
        }
    }

    if std::thread::available_parallelism().map_or(1, std::num::NonZero::get) < 2 {
        return;
    }
    let path = "examples/specifications/acp/ACP_SB_TLC";
    let directory = tempdir("initial-frontier");
    let mut progress = Progress(Vec::new());
    let logs = [1, 4].map(|threads| {
        let log = directory.join(format!("{threads}.ndjson"));
        let settings = Settings {
            threads,
            stop_at: Some(2),
            test_progress_at: Some(1),
            state_log: Some(log.to_string_lossy().into_owned()),
            ..Settings::default()
        };
        let outcome = run_reported(path, &settings, &mut progress);
        let SearchOutcome::Stopped {
            reason,
            checkpoint: Some(checkpoint),
            ..
        } = outcome
        else {
            panic!("ACP did not stop at the second parent");
        };
        assert_eq!(reason, "stopped where TLA_NEXT_STOP_AT asked");
        assert_eq!(
            (checkpoint.expanding, checkpoint.generated, checkpoint.count),
            (2, 22, 22)
        );
        assert_eq!(checkpoint.out_degrees[7], 2);
        std::fs::read(&log).expect("the state log")
    });
    assert_eq!(progress.0, [[15, 15, 14, 2]]);
    assert_eq!(logs[0], logs[1]);
    std::fs::remove_dir_all(directory).expect("remove the state logs");
}

// Threads sharing a level find the states one thread finds, in its order, with its counts, and
// stop where it stops: at a deadlock, a TLCGet, a VIEW and symmetry, whatever the number of threads.
#[test]
fn finds_on_any_number_of_threads_what_one_thread_finds() {
    let models = [
        "examples/specifications/transaction_commit/2PCwithBTM",
        "examples/specifications/byihive/VoucherRedeem",
        "tlc/tlatools/org.lamport.tlatools/test-model/pcal/SyncCons",
        "tlc/tlatools/org.lamport.tlatools/test-model/Echo/MCEcho",
        "tlc/tlatools/org.lamport.tlatools/test-model/EWD840/MC02",
        "tlc/tlatools/org.lamport.tlatools/test-model/TLCGetLevel",
        "tlc/tlatools/org.lamport.tlatools/test-model/suite/test216",
        "tla-rs/test_cases/should_pass/view_symmetry",
        "examples/specifications/ReadersWriters/MC",
    ];
    let mut logged = Vec::new();
    for path in models {
        let one = search_on_threads(path, 1, None, true);
        if !one.1.is_empty() {
            logged.push(path);
        }
        for threads in [2, 4, 16] {
            assert_eq!(
                search_on_threads(path, threads, None, true),
                one,
                "{path} on {threads} threads"
            );
        }
    }
    assert_eq!(logged.len(), 9);
}

// A search stopped where TLA_NEXT_STOP_AT asks, inside a level the threads share or at its end,
// hands over the states one thread found before that state, and the graph of their steps where it
// records one. Without its fingerprints verified, the threads tell the new states and add them,
// with the graph's steps, rather than the search's thread.
#[test]
fn stops_on_any_number_of_threads_where_one_thread_stops() {
    let stops = [
        (
            "examples/specifications/transaction_commit/2PCwithBTM",
            &[0, 1, 7, 100, 333, 1000, 1244, 1245][..],
        ),
        (
            "examples/specifications/ReadersWriters/MC",
            &[1, 7, 100, 1000, 4321, 21_526][..],
        ),
    ];
    for (path, stops) in stops {
        for &stop_at in stops {
            for is_verified in [true, false] {
                let one = search_on_threads(path, 1, Some(stop_at), is_verified);
                for threads in [2, 4, 16] {
                    assert_eq!(
                        search_on_threads(path, threads, Some(stop_at), is_verified),
                        one,
                        "{path} stopped at {stop_at} on {threads} threads, verified: {is_verified}"
                    );
                }
            }
        }
    }
}

#[test]
fn finds_with_its_states_on_disk_what_it_finds_in_memory() {
    let directory = tempdir("spill");
    let models = [
        "examples/specifications/transaction_commit/2PCwithBTM",
        "tla-rs/test_cases/should_pass/view_symmetry",
        "examples/specifications/acp/ACP_NB_WRONG_TLC",
        "tlc/tlatools/org.lamport.tlatools/test-model/suite/test57",
        "tlc/tlatools/org.lamport.tlatools/test-model/TLCGetLevel",
        "tlc/tlatools/org.lamport.tlatools/test-model/EWD840/MC02",
        "tlc/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/Liveness/LiveHourClock",
        "tlc/tlatools/org.lamport.tlatools/test-model/examples/SpecifyingSystems/TLC/ABCorrectness",
        "tlc/tlatools/org.lamport.tlatools/test-model/examples/ewd998/AsyncTerminationDetection",
    ];
    for path in models {
        for (stop_at, is_fingerprint_verified) in [(None, false), (None, true), (Some(100), false)]
        {
            let settings = |spill| Settings {
                stop_at,
                is_fingerprint_verified,
                is_violation_reported: true,
                spill,
                ..Settings::default()
            };
            let memory = search_logged(path, "memory", settings(None));
            for states in [2, 40] {
                let disk = search_logged(
                    path,
                    "disk",
                    settings(Some(SpillTo {
                        directory: directory.clone(),
                        states: Some(states),
                    })),
                );
                assert_eq!(
                    disk, memory,
                    "{path} stopped at {stop_at:?}, verified: {is_fingerprint_verified}, \
                     on disk past {states} states"
                );
            }
        }
    }
    assert_eq!(
        std::fs::read_dir(&directory).expect("a directory").count(),
        0
    );
    std::fs::remove_dir_all(&directory).ok();
}

#[test]
fn replays_a_parent_with_more_successors_than_a_worker_can_buffer() {
    use tla_front::model::{ModelOptions, lower_model};

    let directory = tempdir("worker-fanout");
    let spec = directory.join("Fanout.tla");
    std::fs::write(
        &spec,
        r"---- MODULE Fanout ----
EXTENDS Naturals
VARIABLE x
Init == x \in 1..4
Next == IF x <= 4 THEN x' \in (16*x)..(16*x+15) ELSE x' = x
====
",
    )
    .unwrap();
    let bytes = lower_model(
        &spec,
        "INIT Init\nNEXT Next\n",
        &ModelOptions {
            libraries: &[],
            version: None,
            is_warning_enabled: false,
            is_spec_described: false,
            random_seed: 0,
            root_extendees: &[],
        },
    )
    .unwrap();
    let ir = tla_ir::decode(&bytes).unwrap();
    let check = |workers, spill| {
        let settings = Settings {
            workers,
            threads: workers,
            minimum_shared_level: 1,
            spill,
            ..Settings::default()
        };
        let outcome = tla_engine::on_nesting_stack(|| search(&ir, &settings, &mut Quiet));
        let SearchOutcome::Complete {
            counts,
            fingerprints,
            threads,
            ..
        } = outcome
        else {
            panic!("{}", describe(&outcome));
        };
        assert_eq!(
            (counts.generated, counts.distinct, counts.depth),
            (132, 68, 2)
        );
        if workers > 1 && std::thread::available_parallelism().is_ok_and(|n| n.get() > 1) {
            assert!(threads > 1);
        }
        (
            counts.out_degrees,
            fingerprints.discovery_order().into_owned(),
        )
    };
    let memory = check(1, None);
    assert_eq!(
        check(
            2,
            Some(SpillTo {
                directory: directory.clone(),
                states: Some(4)
            })
        ),
        memory
    );
    std::fs::remove_dir_all(directory).unwrap();
}

// What a search hands its reporter for -dump: how often, and each state it found as printed.
#[derive(Default)]
struct Dumped {
    calls: usize,
    values: usize,
    states: Vec<String>,
}

impl Reporter for Dumped {
    fn initial_states_started(&mut self) {}
    fn initial_states_progress(&mut self, _count: u64) {}
    fn initial_states(&mut self, _generated: u64, _distinct: u64) {}
    fn progress(&mut self, _generated: u64, _distinct: u64, _queued: u64, _depth: u64) {}
    fn print(&mut self, _store: &tla_values::Store, _prints: &tla_engine::Prints) {}
    fn dumped(&mut self, store: &tla_values::Store, states: &[tla_values::Id], width: usize) {
        self.calls += 1;
        self.values = store.value_count();
        self.states = states
            .chunks(width)
            .map(|state| format_values(store, state))
            .collect();
    }
}

#[test]
fn chooses_the_first_matching_subset_without_interning_the_power_set() {
    use tla_front::model::{ModelOptions, lower_model};

    let spec = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/choice/Choice.tla");
    let bytes = lower_model(
        &spec,
        include_str!("choice/Choice.cfg"),
        &ModelOptions {
            libraries: &[],
            version: None,
            is_warning_enabled: false,
            is_spec_described: false,
            random_seed: 0,
            root_extendees: &[],
        },
    )
    .expect("the spec lowers");
    let ir = tla_ir::decode(&bytes).expect("an IR that decodes");
    let settings = Settings {
        is_dumped: true,
        ..Settings::default()
    };
    let mut dumped = Dumped::default();
    let outcome = tla_engine::on_nesting_stack(|| search(&ir, &settings, &mut dumped));
    assert_eq!(
        describe(&outcome),
        "complete: 5 generated, 4 distinct, depth 4"
    );
    assert_eq!(dumped.calls, 1);
    // The first choice takes the empty set from 2^20 subsets. Allow room for startup values.
    assert!(dumped.values < 1 << 16, "{} interned values", dumped.values);
}

fn dump(path: &str, threads: usize) -> (String, Dumped) {
    let bytes = std::fs::read(format!(
        "{}/../../tests/conformance/ir/{path}.ir",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("a golden IR");
    let ir = tla_ir::decode(&bytes).expect("an IR that decodes");
    let settings = Settings {
        threads,
        minimum_shared_level: 1,
        is_dumped: true,
        // As the binary does, which reports the violation itself.
        is_violation_reported: true,
        ..Settings::default()
    };
    let mut dumped = Dumped::default();
    let outcome = tla_engine::on_nesting_stack(|| search(&ir, &settings, &mut dumped));
    (describe(&outcome), dumped)
}

#[test]
fn hands_the_dump_every_state_found_in_order_on_any_number_of_threads() {
    // TLC's distinct states, which -dump writes: all of TCommit's, and those ACP_NB_WRONG_TLC
    // found up to the state that violates AC1, that one included.
    for (path, distinct) in [
        ("examples/specifications/transaction_commit/TCommit", 34),
        ("examples/specifications/acp/ACP_NB_WRONG_TLC", 11852),
    ] {
        let (outcome, one) = dump(path, 1);
        assert_eq!(one.calls, 1, "{path}: {outcome}");
        assert_eq!(one.states.len(), distinct, "{path}: {outcome}");
        let (_, four) = dump(path, 4);
        assert_eq!(four.calls, 1, "{path}");
        assert_eq!(four.states, one.states, "{path}");
    }
}

// A search stopped partway that checkpointed as each level started, then a search that recovers
// from the last checkpoint: the second ends where a search run through ends, without expanding
// the states the first did.
#[test]
fn recovers_from_a_checkpoint_to_the_same_outcome() {
    let models = [
        "examples/specifications/transaction_commit/TCommit",
        "examples/specifications/transaction_commit/2PCwithBTM",
        "examples/specifications/byihive/VoucherRedeem",
    ];
    for path in models {
        for threads in [1, 4] {
            let directory = tempdir(&format!("{}-{threads}", path.replace('/', "-")));
            let through = Settings {
                threads,
                minimum_shared_level: 2,
                ..Settings::default()
            };
            let expected = describe(&run(path, &through));
            assert!(expected.starts_with("complete"), "{path}: {expected}");
            let SearchOutcome::Complete { counts, .. } = run(path, &through) else {
                unreachable!()
            };
            // Interrupted most of the way through, past several levels.
            let stopped = run(
                path,
                &Settings {
                    stop_at: Some(counts.distinct as usize * 3 / 4),
                    checkpoint: Some(CheckpointTo {
                        directory: directory.clone(),
                        every: Duration::ZERO,
                        settings: Default::default(),
                    }),
                    ..through.clone()
                },
            );
            assert!(
                describe(&stopped).starts_with("stopped"),
                "{path}: {}",
                describe(&stopped)
            );
            let saved = checkpoint::read(&directory).expect("a checkpoint");
            assert!(saved.expanding > saved.initial_count, "{path}");
            assert!(saved.expanding < counts.distinct, "{path}");
            let recovered = run(
                path,
                &Settings {
                    recover: Some(directory.clone()),
                    ..through.clone()
                },
            );
            // TLC counts the recovered states as generated, then those generated after.
            let SearchOutcome::Complete { counts: after, .. } = recovered else {
                panic!("{path}: {}", describe(&recovered));
            };
            assert_eq!(
                (after.generated, after.distinct, after.depth),
                (
                    counts.generated - saved.generated + saved.count() as u64,
                    counts.distinct,
                    counts.depth
                ),
                "{path} on {threads} threads"
            );
            std::fs::remove_dir_all(&directory).ok();
        }
    }
}

#[test]
fn declines_a_checkpoint_of_another_model() {
    let directory = tempdir("another-model");
    run(
        "examples/specifications/transaction_commit/TCommit",
        &Settings {
            stop_at: Some(20),
            checkpoint: Some(CheckpointTo {
                directory: directory.clone(),
                every: Duration::ZERO,
                settings: Default::default(),
            }),
            ..Settings::default()
        },
    );
    let recovered = run(
        "examples/specifications/transaction_commit/2PCwithBTM",
        &Settings {
            recover: Some(directory.clone()),
            ..Settings::default()
        },
    );
    assert_eq!(
        describe(&recovered),
        "declined: unsupported: -recover from a checkpoint of another model"
    );
    // The same model checked otherwise, from the same initial states: here without deadlock.
    let bytes = std::fs::read(format!(
        "{}/../../tests/conformance/ir/examples/specifications/transaction_commit/TCommit.ir",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("a golden IR");
    let mut ir = tla_ir::decode(&bytes).expect("an IR that decodes");
    ir.model.check_deadlock = !ir.model.check_deadlock;
    let settings = Settings {
        recover: Some(directory.clone()),
        ..Settings::default()
    };
    let recovered = tla_engine::on_nesting_stack(|| search(&ir, &settings, &mut Quiet));
    assert_eq!(
        describe(&recovered),
        "declined: unsupported: -recover from a checkpoint of another model"
    );
    // A checkpoint cut short, as by a run killed while it wrote it in place.
    let file = checkpoint::file_in(&directory);
    let bytes = std::fs::read(&file).expect("the checkpoint");
    std::fs::write(&file, &bytes[..bytes.len() / 2]).expect("a write");
    let recovered = run(
        "examples/specifications/transaction_commit/TCommit",
        &Settings {
            recover: Some(directory.clone()),
            ..Settings::default()
        },
    );
    assert_eq!(
        describe(&recovered),
        "declined: unsupported: -recover from a checkpoint it can't read"
    );
    std::fs::remove_dir_all(&directory).ok();
}

#[test]
fn diverted_initial_probe_rolls_back_tuple_class_marks() {
    use tla_front::model::{ModelOptions, lower_model};

    let directory = tempdir("diverted-init-marks");
    let spec = directory.join("DivertedMarks.tla");
    std::fs::write(
        &spec,
        r"---- MODULE DivertedMarks ----
EXTENDS Naturals
VARIABLE y
F == [i \in 1..2 |-> 1]
Init ==
    /\ \E <<a, b>> \in {<<1, 1>>} :
        /\ F = <<a, b>>
        /\ [i \in 1..2 |-> 1] = <<a, b>>
    /\ y \in 1..1024
Next == UNCHANGED y
====",
    )
    .expect("spec");
    let bytes = lower_model(
        &spec,
        "INIT Init\nNEXT Next\n",
        &ModelOptions {
            libraries: &[],
            version: None,
            is_warning_enabled: false,
            is_spec_described: false,
            random_seed: 0,
            root_extendees: &[],
        },
    )
    .expect("lower");
    let ir = tla_ir::decode(&bytes).expect("decode");
    let counts = [1, 4].map(|threads| {
        let settings = Settings {
            threads,
            ..Settings::default()
        };
        let outcome = tla_engine::on_nesting_stack(|| search(&ir, &settings, &mut Quiet));
        match outcome {
            SearchOutcome::Complete { counts, .. } => {
                (counts.generated, counts.distinct, counts.depth)
            }
            other => panic!(
                "unexpected outcome on {threads} threads: {}",
                describe(&other)
            ),
        }
    });
    assert_eq!(counts[0], (2048, 1024, 1));
    assert_eq!(counts[1], counts[0]);
    std::fs::remove_dir_all(&directory).ok();
}

#[test]
fn shared_initial_verified_unkeyed_duplicates_report_zero_collisions() {
    use tla_front::model::{ModelOptions, lower_model};

    let directory = tempdir("shared-init-verified");
    let spec = directory.join("VerifiedInit.tla");
    std::fs::write(
        &spec,
        r"---- MODULE VerifiedInit ----
EXTENDS Naturals
VARIABLE x
Init == \E i \in 1..1024 : x = i % 2
Next == UNCHANGED x
====",
    )
    .expect("spec");
    let bytes = lower_model(
        &spec,
        "INIT Init\nNEXT Next\n",
        &ModelOptions {
            libraries: &[],
            version: None,
            is_warning_enabled: false,
            is_spec_described: false,
            random_seed: 0,
            root_extendees: &[],
        },
    )
    .expect("lower");
    let ir = tla_ir::decode(&bytes).expect("decode");
    let results = [1, 4].map(|threads| {
        let settings = Settings {
            threads,
            is_fingerprint_verified: true,
            ..Settings::default()
        };
        let outcome = tla_engine::on_nesting_stack(|| search(&ir, &settings, &mut Quiet));
        match outcome {
            SearchOutcome::Complete {
                counts, collisions, ..
            } => (counts.generated, counts.distinct, collisions),
            other => panic!(
                "unexpected outcome on {threads} threads: {}",
                describe(&other)
            ),
        }
    });
    assert_eq!(results[0], (1026, 2, 0));
    assert_eq!(results[1], results[0]);
    std::fs::remove_dir_all(&directory).ok();
}

#[test]
fn frontier_release_handles_chunk_aligned_level_and_deferred_violation() {
    use tla_front::model::{ModelOptions, lower_model};

    let options = ModelOptions {
        libraries: &[],
        version: None,
        is_warning_enabled: false,
        is_spec_described: false,
        random_seed: 0,
        root_extendees: &[],
    };
    let directory = tempdir("frontier-boundary-deferred");
    let boundary_spec = directory.join("Boundary.tla");
    std::fs::write(
        &boundary_spec,
        r"---- MODULE Boundary ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 1..131072 /\ y = 0
Next == x' = x /\ y' = 1
====",
    )
    .expect("boundary spec");
    let boundary_bytes =
        lower_model(&boundary_spec, "INIT Init\nNEXT Next\n", &options).expect("lower boundary");
    let boundary_ir = tla_ir::decode(&boundary_bytes).expect("decode boundary");
    let boundary_counts = [1, 2].map(|threads| {
        let settings = Settings {
            threads,
            handoff_on_stop: false,
            keeps_fingerprint_order: false,
            ..Settings::default()
        };
        let outcome = tla_engine::on_nesting_stack(|| search(&boundary_ir, &settings, &mut Quiet));
        match outcome {
            SearchOutcome::Complete { counts, .. } => {
                (counts.generated, counts.distinct, counts.depth)
            }
            other => panic!(
                "unexpected boundary outcome on {threads} threads: {}",
                describe(&other)
            ),
        }
    });
    assert_eq!(boundary_counts[0].1, 262_144);
    assert_eq!(boundary_counts[1], boundary_counts[0]);

    let deferred_spec = directory.join("Deferred.tla");
    std::fs::write(
        &deferred_spec,
        r"---- MODULE Deferred ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 1..131073 /\ y = 0
Next == x' = x /\ y' = 1
View == <<x, y>>
Inv == y = 0 \/ x # 4
====",
    )
    .expect("deferred spec");
    let deferred_bytes = lower_model(
        &deferred_spec,
        "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\n",
        &options,
    )
    .expect("lower deferred");
    let deferred_ir = tla_ir::decode(&deferred_bytes).expect("decode deferred");
    let deferred_outcomes = [1, 2].map(|threads| {
        let settings = Settings {
            threads,
            handoff_on_stop: false,
            keeps_fingerprint_order: false,
            is_violation_reported: true,
            ..Settings::default()
        };
        let outcome = tla_engine::on_nesting_stack(|| search(&deferred_ir, &settings, &mut Quiet));
        match outcome {
            SearchOutcome::Stopped {
                reason,
                violation: Some(violation),
                ..
            } => {
                assert_eq!(reason, "an invariant violated");
                let trace: Vec<Vec<i32>> = violation
                    .states
                    .iter()
                    .map(|state| state.iter().map(|&id| violation.store.int_of(id)).collect())
                    .collect();
                trace
            }
            other => panic!(
                "expected invariant violation on {threads} threads, got {}",
                describe(&other)
            ),
        }
    });
    assert_eq!(deferred_outcomes[0], vec![vec![4, 0], vec![4, 1]]);
    assert_eq!(deferred_outcomes[1], deferred_outcomes[0]);
    std::fs::remove_dir_all(&directory).ok();
}

fn tempdir(name: &str) -> std::path::PathBuf {
    let directory =
        std::env::temp_dir().join(format!("tla-next-checkpoint-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a temporary directory");
    directory
}
