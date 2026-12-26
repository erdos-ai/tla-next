mod init;
mod remote;
mod table;
mod visited;
pub use remote::RemoteWorker;
use table::{FILL_NEW, FILL_SEEN, FingerprintSet, Slot};
use visited::Visited;

use std::borrow::Cow;
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::io::Write as _;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, PoisonError};
use std::time::Duration;

use crate::clock::Instant;

use tla_ir::{Index, Ir, LiveTerm, Model, NodeId, PredicateForm, StartupCheck, StartupEvaluation};
use tla_live::{Event, Liveness, Term, Verdict};
use tla_values::fingerprint::{
    Dense, Entries, Fingerprints, Overlaid, Parent, Polynomial, SharedFingerprints,
};
use tla_values::random::JavaRandom;
use tla_values::store::{
    FALSE, KIND_BOOL, KIND_FUNCTION, KIND_INT, KIND_SET, KIND_STRING, KIND_TUPLE, NO_VALUE,
    Outcome, ShapeJoin, TRUE,
};
use tla_values::transfer::{EncodedStates, SharedEncoder, SharedStates, StateEncoder};
use tla_values::{Bail, Id, NESTING_STACK_BYTES, Store};

use crate::compile::builtins::{PROBED_REGISTER_FAILS, PROBED_REGISTER_SET};
use crate::compile::{
    CompileError, Compiler, DISTINCT_SLOT, ENUMERATED_INT, ENUMERATED_NAT, ENUMERATED_SEQ,
    ENUMERATED_STRING, LEVEL_SLOT, NEXT_LEVEL_SLOT, Options, SymmetryElements, TRACE_SLOT,
};
use crate::context::{
    Atom, EngineContext, Startup, StartupDefinition, StartupSymmetry, count_possible,
    first_failing_changed, holds_all,
};
use crate::live::{Diameters, LiveAnswers, LiveGraph, Table, UNKNOWN, answer_atoms};
use crate::machine::{
    EVALUATIONS_SPENT, Eval, Machine, Printed, Prints, Program, Registers, Step, UNASSIGNED,
};
use crate::memo::{EMPTY, MAXIMUM_ENTRIES};
use crate::pool::Pool;
use crate::spill::{RowWriter, SpillTo, Values};
use crate::symmetry::{
    Canonicalizer, Group, NOT_MODEL_VALUES, NamedGroup, close_group, get_permutations, name_group,
};

pub const OUT_DEGREE_BUCKETS: usize = 32;
const PROGRESS_INTERVAL: Duration = Duration::from_secs(60);
const FIRST_PROGRESS: Duration = Duration::from_secs(3);
// TLC checks the temporal properties part way through the search once the graph grew by more than
// a tenth since the last check (TLCGlobals.livenessThreshold), unless the checks took a fifth of
// the time so far (livenessRatio).
const LIVENESS_GROWTH: f64 = 0.1;
const LIVENESS_RATIO: f64 = 0.2;
const PERIODIC_LASSO: &str = "a counterexample part way through the search";

/// The caller's computation of a constant definition TLC computes as it starts
/// (`processConstantDefns`), by its index in the IR's definitions, where the engine fails on it:
/// its value, a boolean, where TLC computes it there without an effect or a warning, which every
/// use then reads; `None` where it doesn't, or the caller can't tell.
#[derive(Clone)]
pub struct Adopter(pub Arc<dyn Fn(Index) -> Option<bool> + Send + Sync>);

impl std::fmt::Debug for Adopter {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("Adopter")
    }
}

/// Rebuild a pure print operand before interning loses the class of its nested values.
pub type RenderTerse = dyn Fn(NodeId, &Store, &[Id], &[Id], bool) -> Option<Vec<u16>> + Send + Sync;

#[derive(Clone)]
pub struct TersePrinter(pub Arc<RenderTerse>);

impl std::fmt::Debug for TersePrinter {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("TersePrinter")
    }
}

#[derive(Clone, Debug)]
pub struct Settings {
    /// Maximum depth for TLC's depth-first iterative-deepening search.
    pub dfid: Option<u32>,
    pub compile: Options,
    /// TLA_NEXT_STOP_AT: the state before whose expansion the search stops.
    pub stop_at: Option<usize>,
    /// TLA_NEXT_FP_VERIFY=1: compare the keys of states whose fingerprints are equal.
    pub is_fingerprint_verified: bool,
    /// TLA_NEXT_STATE_LOG: the file the search writes its states to.
    pub state_log: Option<String>,
    /// TLA_NEXT_LIVE_CHECK=1: take each state's steps through the next-state relation as well as
    /// through TLC's actions, and run each ENABLED answered from the steps, and fail where the two
    /// differ.
    pub is_live_checked: bool,
    /// Whether the caller reports a violation the search stops at itself: the search passes on
    /// what the spec printed before it, and finds the action of each step of its trace.
    pub is_violation_reported: bool,
    /// Return an interpreter checkpoint when a safety search stops.
    pub handoff_on_stop: bool,
    /// Whether a startup definition that fails as TLC starts is evaluated again where it is used,
    /// as TLC does (`processConstantDefns`), rather than declined: the caller vouches that nothing
    /// in the configuration, such as a substitute scoped to a module, makes what the model
    /// evaluates otherwise than the IR says.
    pub is_failed_startup_retried: bool,
    /// TLA_NEXT_WORKERS: how many threads expand a level of states, at most as many as the
    /// machine runs at once.
    pub threads: usize,
    /// The distributed checker that can take runs of a shared level.
    pub distributed: Option<Arc<crate::distributed::Coordinator>>,
    /// How many workers TLC runs with (`-workers`), which TLCGet("config") reports.
    pub workers: usize,
    /// TLA_NEXT_SHARED_LEVEL: the fewest states a level shares between the threads, below which
    /// one thread expands it, since a short level isn't worth the threads' start.
    pub minimum_shared_level: usize,
    /// Whether the temporal properties are checked as the search goes, as TLC does unless
    /// `-lncheck final`.
    pub is_liveness_periodic: bool,
    /// TLA_NEXT_TEST_LIVE_CHECK_AT, for tests: the number of expanded states after which the
    /// search checks the temporal properties the first time, rather than after FIRST_PROGRESS.
    pub test_live_check_at: Option<usize>,
    /// TLA_NEXT_TEST_MEMO_ENTRIES, for tests: the room the memo tables of the search's machines
    /// share, rather than MAXIMUM_ENTRIES, so that a small model fills them.
    pub test_memo_entries: Option<usize>,
    /// TLA_NEXT_TEST_EVALUATIONS, for tests: how many bodies of recursive definitions the search's
    /// machines may evaluate between them before it stops with EVALUATIONS_SPENT.
    pub test_evaluations: Option<u64>,
    /// TLA_NEXT_TEST_PROGRESS_AT, for tests: the state whose claim by a thread of a shared level
    /// has the search report its progress then, as it does on TLC's schedule.
    pub test_progress_at: Option<usize>,
    /// Interval between the distributed server's progress reports, including the first.
    pub progress_interval: Option<Duration>,
    /// Whether the search hands every state it found to [`Reporter::dumped`] as it ends, for
    /// `-dump`.
    pub is_dumped: bool,
    /// Whether the search records what TLC's `DotStateWriter` writes, for `-dump dot`, and hands
    /// it to [`Reporter::dotted`] as it ends.
    pub is_dot_dumped: bool,
    /// `-continue`: the search reports each invariant violated to [`Reporter::continued`] and goes
    /// on, on one thread, in the order TLC's worker finds them.
    pub is_continued: bool,
    /// Run the search serially with source-level debugger instrumentation.
    pub is_debugged: bool,
    /// What the caller tells the system of a large region of memory the search has just allocated
    /// and not yet touched, its address and length in bytes: the state table, from 32 MB, whose
    /// probes land anywhere in it. The CLI asks Linux to back it with huge pages.
    pub large_region_advice: Option<Advice>,
    /// Where the Json module's operators read and write their files.
    pub json_files: JsonFiles,
    /// Computes a constant definition TLC computes as it starts where the engine fails on it
    /// (`Adopter`).
    pub adopter: Option<Adopter>,
    pub terse_printer: Option<TersePrinter>,
    /// `-checkpoint`: where and how often the search writes what it has found as a level starts
    /// (`crate::checkpoint`).
    pub checkpoint: Option<crate::checkpoint::CheckpointTo>,
    /// `-recover`: the directory of a checkpoint the search goes on from, in place of the
    /// states the initial predicate gives, which it computes again and checks against the
    /// checkpoint's.
    pub recover: Option<std::path::PathBuf>,
    /// Spill the breadth-first queue and trace to this directory.
    pub spill: Option<SpillTo>,
    /// Maximum bytes for the in-memory fingerprint table when spilling is enabled.
    pub fingerprint_bytes: Option<usize>,
    /// Whether `SearchFingerprints` must retain fingerprints in discovery order. When false and
    /// nothing inside the search needs ordered fingerprints, the duplicate list is omitted.
    pub keeps_fingerprint_order: bool,
}

/// See [`Settings::large_region_advice`].
pub type Advice = fn(address: *const u8, length: usize);

/// Where the Json module's operators read and write their files: the machine's, or, for a host
/// that answers for the files itself, as the library does, the host's (`HostFiles`). Where the
/// caller reads and writes them itself, the engine declines the operators.
#[derive(Clone, Debug, Default)]
pub enum JsonFiles {
    #[default]
    System,
    Host(Arc<HostFiles>),
    Declined,
}

/// The host's files the Json module's operators read and write. The engine reads what the host
/// read for it before the search, or what the search wrote since, and stops at a file the host
/// hasn't read, which it keeps for the host to read before the search runs again. It keeps what
/// the operators write, each file with the text it was last written with, in the order the files
/// were first written, which the host writes once the search ends.
#[derive(Debug, Default)]
pub struct HostFiles {
    /// Each file the host read, or found none at.
    read: HashMap<String, Option<Vec<u8>>>,
    unread: Mutex<Vec<String>>,
    written: Mutex<Vec<(String, Vec<u8>)>>,
}

pub enum HostRead {
    Bytes(Vec<u8>),
    Missing,
    Unread,
}

impl HostFiles {
    pub fn new(read: impl IntoIterator<Item = (String, Option<Vec<u8>>)>) -> HostFiles {
        HostFiles {
            read: read.into_iter().collect(),
            ..HostFiles::default()
        }
    }

    pub fn read(&self, path: &str) -> HostRead {
        if let Some((_, text)) = lock(&self.written).iter().find(|(other, _)| other == path) {
            return HostRead::Bytes(text.clone());
        }
        match self.read.get(path) {
            Some(Some(bytes)) => HostRead::Bytes(bytes.clone()),
            Some(None) => HostRead::Missing,
            None => {
                let mut unread = lock(&self.unread);
                if !unread.iter().any(|other| other == path) {
                    unread.push(path.to_owned());
                }
                HostRead::Unread
            }
        }
    }

    pub fn write(&self, path: String, bytes: Vec<u8>) {
        let mut written = lock(&self.written);
        match written.iter_mut().find(|(other, _)| *other == path) {
            Some((_, text)) => *text = bytes,
            None => written.push((path, bytes)),
        }
    }

    /// The files the search would have read that the host hasn't.
    pub fn take_unread(&self) -> Vec<String> {
        std::mem::take(&mut *lock(&self.unread))
    }

    pub fn take_written(&self) -> Vec<(String, Vec<u8>)> {
        std::mem::take(&mut *lock(&self.written))
    }
}

fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

const MERGE_PREFETCH: usize = 16;

pub const MINIMUM_SHARED_LEVEL: usize = 512;

const SHARED_WORK: Duration = Duration::from_micros(500);
const THREAD_WORK: Duration = Duration::from_micros(100);

impl Default for Settings {
    fn default() -> Settings {
        Settings {
            dfid: None,
            compile: Options::default(),
            stop_at: None,
            is_fingerprint_verified: false,
            state_log: None,
            is_live_checked: false,
            is_violation_reported: false,
            handoff_on_stop: true,
            is_failed_startup_retried: false,
            threads: 1,
            distributed: None,
            workers: 1,
            minimum_shared_level: MINIMUM_SHARED_LEVEL,
            is_liveness_periodic: false,
            test_live_check_at: None,
            test_memo_entries: None,
            test_evaluations: None,
            test_progress_at: None,
            progress_interval: None,
            is_dumped: false,
            is_dot_dumped: false,
            is_continued: false,
            is_debugged: false,
            large_region_advice: None,
            json_files: JsonFiles::System,
            adopter: None,
            terse_printer: None,
            checkpoint: None,
            recover: None,
            spill: None,
            fingerprint_bytes: None,
            keeps_fingerprint_order: true,
        }
    }
}

const COLLAPSED_DUMP: &str = "dumping a state that may hold a set TLC prints by its parts";

// TLC writes each stuttering step after its state's successors (`Worker.doNextCheckLiveness`).
fn dump(
    machine: &Machine<'_>,
    reporter: &mut dyn Reporter,
    (states, parents): (&[Id], &[i32]),
    width: usize,
    recovered: usize,
    stuttered: Option<usize>,
) {
    if machine.program.holds_collapsed() {
        reporter.undumped(COLLAPSED_DUMP);
        return;
    }
    let Some(stuttered) = stuttered.filter(|_| width > 0) else {
        reporter.dumped(&machine.store, states, width);
        return;
    };
    let count = states.len() / width;
    let state = |index: usize| &states[index * width..(index + 1) * width];
    let mut written =
        Vec::with_capacity(states.len() + stuttered.saturating_sub(recovered) * width);
    let mut next = 0;
    while next < count && parents[next] < 0 {
        written.extend_from_slice(state(next));
        next += 1;
    }
    for expanded in 0..stuttered.min(recovered + count) {
        while next < count && parents[next] == expanded as i32 {
            written.extend_from_slice(state(next));
            next += 1;
        }
        if expanded >= recovered {
            written.extend_from_slice(state(expanded - recovered));
        }
    }
    reporter.dumped(&machine.store, &written, width);
}

fn dump_dot(machine: &Machine<'_>, reporter: &mut dyn Reporter, log: &DotLog) {
    if machine.program.holds_collapsed() {
        reporter.undotted(COLLAPSED_DUMP);
    } else {
        reporter.dotted(&machine.store, log);
    }
}

/// What TLC's model checker hands its `DotStateWriter` as it searches, in that order: each new
/// initial state in the model (`DoInitFunctor.addElement`), and each step to a successor in the
/// model as TLC puts the successor's fingerprint in its set (`Worker.isSeenState`).
#[derive(Default)]
pub struct DotLog {
    pub writes: Vec<DotWrite>,
}

pub enum DotWrite {
    Initial {
        fingerprint: u64,
        state: Vec<Id>,
    },
    Step {
        from: u64,
        /// TLC's level of the state expanded (`TLCState.getLevel`).
        level: u64,
        to: u64,
        /// The successor, where it is new: TLC writes its node then.
        state: Option<Vec<Id>>,
        /// The position of the action the step took among the model's actions, where the search
        /// takes the steps through them.
        action: Option<u32>,
    },
}

pub trait Reporter {
    fn dfid_level(&mut self, _level: u32, _generated: u64, _distinct: u64) {}
    fn dfid_expanded(&mut self, _depth: u32, _fingerprint: u64) {}
    fn initial_states_started(&mut self);
    fn initial_states_progress(&mut self, count: u64);
    fn initial_states(&mut self, generated: u64, distinct: u64);
    fn progress(&mut self, generated: u64, distinct: u64, queued: u64, depth: u64);
    /// TLC starts to check the temporal properties of its `branches` on the graph of the first
    /// `expanded` states, part way through the search, whose behavior graphs have `states` states
    /// summed over the branches: `counts` are the states generated, the states found and the
    /// depth so far.
    fn liveness_started(
        &mut self,
        _branches: u64,
        _expanded: u64,
        _states: u64,
        _counts: [u64; 3],
    ) {
    }
    /// The check part way through the search found the properties hold so far.
    fn liveness_finished(&mut self) {}
    /// The search starts to write a checkpoint (`Settings::checkpoint`), TLC's
    /// TLC_CHECKPOINT_START.
    fn checkpoint_started(&mut self) {}
    /// The checkpoint is written, TLC_CHECKPOINT_END.
    fn checkpoint_finished(&mut self) {}
    /// The search went on from a checkpoint (`Settings::recover`) with `distinct` states found
    /// and `queued` of them not yet expanded, TLC_CHECKPOINT_RECOVER_END. The initial states it
    /// reported computing were computed again to check the checkpoint, which TLC doesn't.
    fn recovered(
        &mut self,
        _distinct: u64,
        _queued: u64,
        _written: crate::checkpoint::RunSettings,
    ) {
    }
    /// A simulation's progress, every minute (`Simulator.ProgressReport`): the states checked,
    /// the traces started, and TLC's packed mean and squared deviations of their lengths.
    fn simulation_progress(&mut self, _generated: u64, _traces: u64, _lengths: i64) {}
    /// What Print or PrintT printed: the values, as ids of the search's store.
    fn print(&mut self, store: &Store, prints: &Prints);
    /// A complete initial state or a successor generated while debugging.
    fn debug_state(&mut self, _store: &Store, _state: &[Id], _previous: Option<&[Id]>) {}
    /// Observer for the checking thread's evaluator and state generator.
    fn debugger(&self) -> Option<Arc<dyn crate::debug::Observer>> {
        None
    }
    /// What Print or PrintT printed while TLC started: as the substitutes and constant
    /// definitions were evaluated, before [`Reporter::startup_done`], then as the assumptions
    /// were. The interpreter printed it already where it handed the search over.
    fn startup_print(&mut self, _store: &Store, _prints: &Prints) {}
    /// TLC_EXCEPT_APPLIED_TO_UNKNOWN_FIELD, identifying the EXCEPT base expression.
    fn warning(&mut self, _warning: &crate::RuntimeWarning) {}
    /// The sets the symmetry permutes that hold fewer than two elements, by name, which TLC warns
    /// about once it has evaluated the symmetry (2300, `TLC_SYMMETRY_SET_TOO_SMALL`). The
    /// interpreter warned already where it handed the search over.
    fn symmetry_sets_too_small(&mut self, _names: &[String]) {}
    /// Whether each of the IR's startup predicates TLC accepted evaluated to TRUE, which TLC warns
    /// about for an invariant (2149, `TLC_INVARIANT_CONSTANT_LEVEL`): all of them, or those before
    /// the one whose value it rejects, before [`SearchOutcome::ConfigError`].
    fn startup_predicates(&mut self, _holding: &[bool]) {}
    /// TLC has evaluated the substitutes, the constant definitions and the symmetry, and prints
    /// what it prints itself before it checks the assumptions.
    fn startup_done(&mut self) {}
    /// Whether TLC computes the startup definition at this position of the IR's, a PrintT of an
    /// expression without effects the engine can't compute (`Compiler::is_pure_print`), which the
    /// reporter then words (`Prints::unworded`): the warnings TLC prints as it computes the
    /// argument, before its print, where it does. A reporter that can't tell says it doesn't.
    fn computes_startup_print(&mut self, _position: usize) -> Option<Vec<tla_ir::RuntimeWarning>> {
        None
    }
    /// Whether TLC, computing the register probe at this position of the IR's
    /// (`tla_ir::Startup::register_probes`) as it starts, fails on it before any effect, where the
    /// engine stopped at a limit of its own before any: then TLC swallows the failure and computes
    /// the definition again at each use, as the engine does. A reporter that can't tell says it
    /// doesn't.
    fn fails_register_probe(&mut self, _position: usize) -> bool {
        false
    }
    fn failing_startup_dependent(
        &mut self,
        _order: usize,
        _prints: usize,
        _random: u64,
    ) -> Option<LeftStartup> {
        None
    }
    fn computes_left_startup(
        &mut self,
        _position: usize,
        _printed: usize,
        _random: u64,
    ) -> Option<LeftStartup> {
        None
    }
    /// Confirms swallowed failures, warning-only definitions and prints the engine could not
    /// compute before the search reports anything about startup.
    fn confirm_startup(&mut self, definitions: &[StartupEvaluation]) -> Result<(), String> {
        if definitions
            .iter()
            .any(|entry| entry.check == StartupCheck::Limited)
        {
            return Err(
                "a warning-only startup definition at a limit of the engine's, which nothing confirms TLC computes quietly".into(),
            );
        }
        if definitions.iter().any(|entry| entry.unworded) {
            return Err("a startup print the engine can't compute, which nothing words".into());
        }
        if definitions.iter().any(StartupEvaluation::failed) {
            return Err(
                "a startup definition that fails, which nothing confirms TLC fails on".into(),
            );
        }
        Ok(())
    }
    /// Checks the assumption at this position of the IR's assumptions, which the engine can't
    /// evaluate (AssertError, which compares TLC's message for a failure), after those before it
    /// held, and reports what it prints. `Err` declines the model.
    fn check_assumption(&mut self, _position: u32) -> Result<Delegated, String> {
        Err(DELEGATED_ASSUMPTION.into())
    }
    /// Computes the AssertError application at this node, which the engine can't evaluate and
    /// whose value is the same wherever TLC evaluates it, as TLC does after the startup's
    /// definitions. `Err` declines the model.
    fn check_constant(&mut self, _node: u32) -> Result<bool, String> {
        Err(DELEGATED_ASSUMPTION.into())
    }
    /// Whether the caller wants the search to end, as when nothing more it prints can be right.
    /// The search asks where it checks its progress, so it ends within 256 states or one level's
    /// share of the workers, and declines the model.
    fn is_cancelled(&self) -> bool {
        false
    }
    /// Every state the search found, in the order it found them, `width` ids of `store` each, as
    /// TLC's `-dump` writes them (`StateWriter`): once, as the search ends, where
    /// `Settings::is_dumped`. A search that ends without calling it, such as one stopped computing
    /// its initial states, leaves the dump to its caller.
    fn dumped(&mut self, _store: &Store, _states: &[Id], _width: usize) {}
    /// In place of `dumped`, where the store may hold a value of a state that it prints otherwise
    /// than TLC writes it: why.
    fn undumped(&mut self, _reason: &'static str) {}
    fn first_dot_state(&mut self, _store: &Store, _log: &DotLog) -> Result<(), &'static str> {
        Ok(())
    }
    /// What TLC's `DotStateWriter` wrote as the search went, for `-dump dot`: once, as the search
    /// ends, where `Settings::is_dot_dumped`, with the states in ids of `store`.
    fn dotted(&mut self, _store: &Store, _log: &DotLog) {}
    /// In place of `dotted`, where the store may hold a value of a state that it prints otherwise
    /// than TLC writes it: why.
    fn undotted(&mut self, _reason: &'static str) {}
    /// Under `-continue`, a violation the search goes on past, as TLC reports it when it finds
    /// it.
    fn continued(&mut self, _trace: ContinuedTrace<'_>) {}
}

/// A violation a search under `-continue` goes on past, with what rebuilding its trace as TLC
/// prints it takes, as a [`Violation`] holds it.
pub struct ContinuedTrace<'s> {
    pub is_dfid: bool,
    pub holds_collapsed: bool,
    pub kind: Continued,
    /// The states from an initial state to the one that violates, ids of `store`.
    pub states: Vec<Vec<Id>>,
    pub store: &'s Store,
    pub startup: &'s [Id],
    pub chosen: &'s [(u32, Id)],
    pub startup_random: u64,
    /// The state of the generator TLC's worker goes on drawing from as it finds the last state
    /// again; none for an initial state.
    pub random: Option<u64>,
    pub registers: &'s Registers,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Continued {
    /// An initial state violates the invariant at this position in the model's invariants.
    InitialInvariant(usize),
    /// A state violates the invariant at this position in the model's invariants.
    Invariant(usize),
    /// A step violates the action property at this position in the model's action properties.
    ActionProperty(usize),
}

pub const DELEGATED_ASSUMPTION: &str = "unsupported: AssertError";

const LEFT_STARTUP: &str = "unsupported: a startup definition the engine doesn't compile, which the trace evaluator doesn't compute as TLC starts";

/// What TLC has as it computes a startup definition the engine left to its reporter
/// (`Reporter::computes_left_startup`).
pub struct LeftStartup {
    pub failed: bool,
    /// How many prints it makes.
    pub prints: usize,
    /// The state it leaves TLC's generator in.
    pub random: u64,
}

pub struct Delegated {
    /// Whether it holds, or `None` where it fails to evaluate.
    pub holds: Option<bool>,
    /// The state it leaves TLC's generator in.
    pub random: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub generated: u64,
    pub distinct: u64,
    /// The states found and not yet expanded: none for a search that completed, and those left
    /// where a check part way through it found a counterexample.
    pub queued: u64,
    pub depth: u64,
    pub initial_generated: u64,
    pub initial_distinct: u64,
    pub out_degrees: [u64; OUT_DEGREE_BUCKETS],
}

/// The search up to the state it was expanding when it stopped (`EngineCheckpoint`): the states
/// found before that expansion, with their parents and the counts so far.
pub struct Checkpoint {
    pub expanding: u64,
    pub count: u64,
    pub generated: u64,
    pub initial_generated: u64,
    pub out_degrees: [u64; OUT_DEGREE_BUCKETS],
    pub states: SharedStates,
    pub parents: Vec<i32>,
    /// What TLC fingerprints in place of each state when that isn't the state, its view, with
    /// the width of each.
    pub keys: Option<(SharedStates, u32)>,
    /// The steps of the states expanded, for the interpreter to replay and check temporal
    /// properties on, when the search records them.
    pub graph: Option<GraphCheckpoint>,
    /// What each `_POSSIBLE` predicate counted before the expansion the interpreter goes on
    /// from, or -1 where it wasn't evaluated.
    pub possible: Vec<i64>,
    /// The value TLC computed at startup of each of the model's startup definitions, as one row,
    /// unless one is a value the encoding has no tag for, such as a function TLC keeps lazy.
    pub startup: Option<SharedStates>,
    /// The state of the generator the startup left (`JavaRandom::state`).
    pub startup_random: u64,
    /// The symmetry group the search reduced by, if any.
    pub symmetry: Option<NamedGroup>,
}

/// TLC's registers once the search completes, which a postcondition reads, with the store their
/// ids are of.
pub struct FinalRegisters {
    pub registers: Registers,
    pub store: Store,
}

fn take_registers(machine: &mut Machine<'_>) -> Option<Box<FinalRegisters>> {
    (!machine.registers.is_empty()).then(|| {
        Box::new(FinalRegisters {
            registers: std::mem::take(&mut machine.registers),
            store: std::mem::replace(&mut machine.store, Store::new()),
        })
    })
}

/// The steps of a search (`EngineGraph`): for each of the first `expanded` states, how many
/// successors it generated, how many of them were new, and the states, in the model, its steps went
/// to in the order generated, each labelled with its action when the search took TLC's actions.
pub struct GraphCheckpoint {
    pub expanded: u64,
    pub successor_counts: Vec<u32>,
    pub new_counts: Vec<u32>,
    pub edge_offsets: Vec<u32>,
    pub edges: Vec<u32>,
    pub labels: Option<Vec<u32>>,
    /// How many initial states the search had generated when it found each it kept.
    pub initial_counts: Vec<u64>,
    /// Whether the steps are those TLC's ENABLED finds: no shortcut passed a walk.
    pub is_enabled_exact: bool,
    /// The answers to each of the liveness checker's atoms.
    pub tables: Vec<Table>,
}

pub struct SearchFingerprints {
    count: usize,
    ordered: Option<Values<u64>>,
    visited: Option<Visited>,
}

impl std::fmt::Debug for SearchFingerprints {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.discovery_order().fmt(f)
    }
}

impl SearchFingerprints {
    pub fn len(&self) -> usize {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    pub fn for_each_in_memory(&self, mut visit: impl FnMut(u64)) {
        match &self.ordered {
            Some(ordered) => {
                let _ = ordered.for_chunks(ordered.len(), |chunk| {
                    for &fp in chunk {
                        visit(fp);
                    }
                    Ok(())
                });
            }
            None => {
                if let Some(visited) = &self.visited {
                    visited.for_each_in_memory(visit);
                }
            }
        }
    }

    /// Drains all fingerprints into `partitions` buckets indexed by `fp >> shift`, freeing each
    /// in-memory visited shard slab as it is read.
    pub fn drain_partitioned(
        &mut self,
        partitions: usize,
        shift: u32,
        threads: usize,
    ) -> std::io::Result<Vec<Vec<Vec<u64>>>> {
        let wrap = |buckets: Vec<Vec<u64>>| -> Vec<Vec<Vec<u64>>> {
            buckets
                .into_iter()
                .map(|bucket| {
                    if bucket.is_empty() {
                        Vec::new()
                    } else {
                        vec![bucket]
                    }
                })
                .collect()
        };
        if let Some(visited) = &self.visited {
            if !visited.is_spilled() {
                let mut visited = self.visited.take().expect("visited set");
                self.ordered = None;
                self.count = 0;
                return Ok(visited.drain_partitioned(partitions, shift, threads));
            }
            let reserve = (self.count / partitions)
                .saturating_add(self.count / partitions / 16)
                .saturating_add(16);
            let mut buckets: Vec<Vec<u64>> = (0..partitions)
                .map(|_| Vec::with_capacity(reserve))
                .collect();
            visited.visit_sorted(|fp| {
                buckets[(fp >> shift) as usize].push(fp);
                Ok(())
            })?;
            self.visited = None;
            self.ordered = None;
            self.count = 0;
            return Ok(wrap(buckets));
        }
        let Some(ordered) = &self.ordered else {
            return Ok((0..partitions).map(|_| Vec::new()).collect());
        };
        let len = ordered.len();
        let reserve = (len / partitions)
            .saturating_add(len / partitions / 16)
            .saturating_add(16);
        let mut buckets: Vec<Vec<u64>> = (0..partitions)
            .map(|_| Vec::with_capacity(reserve))
            .collect();
        ordered.for_chunks(len, |chunk| {
            for &fp in chunk {
                buckets[(fp >> shift) as usize].push(fp);
            }
            Ok(())
        })?;
        self.ordered = None;
        self.count = 0;
        Ok(wrap(buckets))
    }

    pub fn try_discovery_order(&self) -> std::io::Result<Cow<'_, [u64]>> {
        match &self.ordered {
            Some(ordered) if ordered.is_spilled() => {
                let mut all = Vec::with_capacity(ordered.len());
                ordered.for_chunks(ordered.len(), |chunk| {
                    all.extend_from_slice(chunk);
                    Ok(())
                })?;
                Ok(Cow::Owned(all))
            }
            Some(ordered) => Ok(ordered.all(ordered.len())),
            None => {
                let mut all = Vec::with_capacity(self.count);
                if let Some(visited) = &self.visited {
                    if visited.is_spilled() {
                        visited.visit_sorted(|fp| {
                            all.push(fp);
                            Ok(())
                        })?;
                    } else {
                        visited.for_each_in_memory(|fp| all.push(fp));
                    }
                }
                Ok(Cow::Owned(all))
            }
        }
    }

    pub fn discovery_order(&self) -> Cow<'_, [u64]> {
        self.try_discovery_order()
            .expect("reading spilled fingerprints")
    }

    pub fn visit_sorted(
        &self,
        mut visit: impl FnMut(u64) -> std::io::Result<()>,
    ) -> std::io::Result<()> {
        if let Some(set) = &self.visited {
            return set.visit_sorted(visit);
        }
        let mut ordered = self.discovery_order().into_owned();
        ordered.sort_unstable();
        ordered.into_iter().try_for_each(&mut visit)
    }

    pub fn disk_distance(&self) -> std::io::Result<Option<u64>> {
        match &self.visited {
            Some(set) => set.disk_distance(),
            None => Ok(None),
        }
    }
}

pub enum SearchOutcome {
    /// The engine doesn't take the model, for this reason, before producing any state or
    /// reporting anything.
    Declined(String),
    /// The recursive constant substitute at this position reached the engine's depth bound.
    SubstituteTooDeep(usize),
    /// The assumption TLC reports by this name is false (2104).
    AssumptionViolated {
        name: String,
    },
    /// A constant definition the configuration names has a value TLC rejects, with TLC's
    /// configuration error, after the startup reported what the constant definitions printed.
    ConfigError {
        message: String,
    },
    /// TLC's startup threw an exception, this its class and message as TLC reports them after
    /// `UNEXPECTED_HEAD`, which TLC reports as an exception it didn't expect, after the startup
    /// reported what the constant definitions printed.
    StartupException {
        message: String,
    },
    /// The assumption at this position of the IR's assumptions failed to evaluate (2105), after
    /// the startup reported what it printed, the assumptions before it included. Only where
    /// `Settings::is_violation_reported`; elsewhere the engine declines.
    AssumptionFailed {
        position: u32,
        existing_serialize_file: Option<String>,
        /// Whether each startup definition failed as TLC started, where the engine evaluates it
        /// again at each use.
        failed_startup: Vec<bool>,
    },
    DfidAssumptionRegisterFailure {
        name: String,
    },
    DfidViolation(Box<Violation>),
    DfidNextFailure(Box<Violation>),
    DfidInvariantFailure(Box<Violation>),
    DfidInitialInvariantFailure(Box<Violation>),
    /// DFID failed to evaluate the model as it computed the initial states, with no state to
    /// show (`DFIDModelChecker.modelCheckImpl` reports it as an exception it didn't expect).
    DfidInitialFailure(Box<Violation>),
    DfidActionFailure(Box<Violation>),
    DfidInitialRegisterFailure {
        state: Option<Vec<Id>>,
        store: Box<Store>,
        replay_output: Vec<Printed>,
        replay_failed: bool,
        generated: u64,
        distinct: u64,
    },
    DfidInitialIncomplete {
        state: Vec<Id>,
        store: Box<Store>,
        holds_collapsed: bool,
    },
    DfidIncomplete {
        states: Vec<Vec<Id>>,
        store: Box<Store>,
        action: u32,
        holds_collapsed: bool,
        generated: u64,
        distinct: u64,
    },
    DfidUnsupported {
        multiple_workers: bool,
    },
    DfidLimited {
        generated: u64,
        distinct: u64,
    },
    Complete {
        counts: Box<Counts>,
        /// With temporal properties, the whole search for the interpreter to print a
        /// counterexample from or to check them on, unless they hold.
        checkpoint: Option<Box<Checkpoint>>,
        /// With temporal properties, what checking them found.
        liveness: Option<Liveness>,
        /// For each state of a lasso the check found, the position of the first of TLC's actions
        /// that takes it to the next state of the lasso (from the last, the cycle's first), or
        /// `None` where none does or it stutters; empty without a lasso or a walk of the actions.
        lasso_actions: Vec<Option<u32>>,
        /// The lasso's states and the actions of its steps, where the caller reports the
        /// violation itself and the search labelled every step TLC labels.
        violation: Option<Box<Violation>>,
        /// TLC's fingerprint of each state's key, in the order found.
        fingerprints: Box<SearchFingerprints>,
        value_count: usize,
        /// The most threads a level was shared between, 1 where none was.
        threads: usize,
        /// Under TLA_NEXT_FP_VERIFY, how many fingerprints two different keys shared.
        collisions: u64,
        /// What each `_POSSIBLE` predicate counted, or -1 where it wasn't evaluated.
        possible: Vec<i64>,
        /// TLC's registers once the search completes, where TLCSet set any.
        registers: Option<Box<FinalRegisters>>,
    },
    /// The search stopped, with a checkpoint unless it stopped computing the initial states, as
    /// the TypeScript engine computes them before the part of its search that hands over a
    /// checkpoint: the interpreter then starts from scratch.
    Stopped {
        reason: String,
        checkpoint: Option<Box<Checkpoint>>,
        collisions: u64,
        /// What TLC reports for the stop, when the engine knows it.
        violation: Option<Box<Violation>>,
    },
    /// The engine broke one of its own invariants, or a self-check failed
    /// (`EngineInvariantError`).
    Invariant(String),
}

enum ReplaySet {
    Local(Box<Visited>),
    Sharded(Vec<u64>),
}

#[derive(Default)]
pub struct ReplayFingerprints {
    set: Option<ReplaySet>,
    count: usize,
    extra: [Option<u64>; 2],
}

impl ReplayFingerprints {
    pub fn is_empty(&self) -> bool {
        self.count == 0 && self.extra == [None, None]
    }

    pub fn contains(&self, fingerprint: u64) -> Outcome<bool> {
        if self.extra.contains(&Some(fingerprint)) {
            return Ok(true);
        }
        match &self.set {
            Some(ReplaySet::Local(set)) => Ok(set
                .find(fingerprint)?
                .is_ok_and(|index| (index as usize) < self.count)),
            Some(ReplaySet::Sharded(ordered)) => Ok(ordered.binary_search(&fingerprint).is_ok()),
            None => Ok(false),
        }
    }
}

pub struct Violation {
    pub kind: ViolationKind,
    /// The states of the trace, each as its variables' values in the engine's order, ids of
    /// `store`.
    pub states: Vec<Vec<Id>>,
    /// For each step of the trace, the position in the model's actions of the first of TLC's
    /// actions that takes it, or `None` where the search didn't find it, as under SYMMETRY or a
    /// VIEW, whose stored states aren't the ones TLC prints.
    pub labels: Vec<Option<u32>>,
    /// The counts TLC reports after the trace.
    pub counts: StopCounts,
    /// Whether a value of `store` may print otherwise than TLC prints it: an enumeration of a set
    /// TLC prints by its parts (`Program::holds_collapsed`).
    pub holds_collapsed: bool,
    pub store: Store,
    /// The value TLC computed at startup of each of the model's startup definitions, ids of
    /// `store`.
    pub startup: Vec<Id>,
    /// The value the search computed of each constant definition whose body is a CHOOSE over a
    /// set, by its position in the IR's definitions, ids of `store`, but those it fails to.
    pub chosen: Vec<(u32, Id)>,
    /// The state of the generator the startup left (`JavaRandom::state`).
    pub startup_random: u64,
    /// The state of the generator where an invariant of the last state stopped the search, which
    /// TLC's worker goes on drawing from as it finds that state again.
    pub random: Option<u64>,
    /// The symmetry group the search reduced by, if any.
    pub symmetry: Option<NamedGroup>,
    /// TLC's registers as the search left them, ids of `store`.
    pub registers: Registers,
    /// Each `_POSSIBLE` predicate's count as the search left it, which TLC checks with the
    /// postconditions after it reports the violation.
    pub possible: Vec<i64>,
    /// After an invariant that fails to evaluate past the initial states, TLC's set of
    /// fingerprints when it stopped, including the failing state where TLC added it.
    pub fingerprints: ReplayFingerprints,
    /// Where the search held what it printed for the liveness checker, what TLC prints as it adds
    /// the state it stopped at to the behavior graphs once it has reported the stop, after the
    /// trace and before any replay of the expansion (`Worker.run`): each print's values, ids of
    /// `store`. `None` where nothing prints.
    pub added: Option<Vec<Prints>>,
    /// The behavior to the tableau node that accepts every behavior TLC reaches as it adds the
    /// state it stopped at to the behavior graphs, once it has reported the stop, which it
    /// reports next (`LiveCheck#printErrorTrace`), as on its Github710d.
    pub accepted: Option<Box<AcceptedTrace>>,
}

/// A path to a tableau node that accepts every behavior: its states, as a `Violation`'s, whose
/// actions the caller finds, and the positions of the properties TLC names.
pub struct AcceptedTrace {
    pub states: Vec<Vec<Id>>,
    pub violated: Vec<usize>,
}

/// The atom at this position of the IR's `model.atoms` that fails as TLC adds a deadlocked state
/// to the behavior graphs: on the state or, `is_extra`, on its stuttering step, its only step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeadlockAtom {
    pub atom: u32,
    pub is_extra: bool,
}

pub enum ViolationKind {
    /// An initial state violates an invariant: its position in the model's invariants, then
    /// past them in its properties checked as invariants.
    InitialInvariant(usize),
    /// An initial state violates the state predicate of a property at this position in the
    /// model's initial predicates.
    InitialPredicate(usize),
    /// The last state of the trace violates an invariant, as an `InitialInvariant` names it.
    Invariant(usize),
    /// The last step of the trace violates the action property at this position in the model's
    /// action properties.
    ActionProperty(usize),
    /// The last state of the trace has no successors. TLC adds it to the behavior graphs after it
    /// reports the deadlock, where it may fail evaluating an atom, whose call stack it prints
    /// after the trace.
    Deadlock {
        atom: Option<DeadlockAtom>,
    },
    /// A simulated behavior violates the temporal properties (`LiveCheck1.printErrorTrace`): the
    /// trace's states up to its counterexample's, the cycle from `loop_start` on, which steps back
    /// by the action at `back` in the model's actions, the behavior's next step, or stutters; and
    /// the positions of the properties TLC names.
    SimulatedLasso {
        loop_start: usize,
        back: Option<u32>,
        violated: Vec<usize>,
    },
    /// The trace is a lasso whose cycle starts at the state at `loop_start` and goes back to it,
    /// by the action at `loop_label` in the model's actions; `None` where the cycle is the last
    /// state alone, which stutters.
    Lasso {
        loop_start: usize,
        loop_label: Option<u32>,
        /// What the atoms printed as TLC found the properties the lasso violates, once it had
        /// rebuilt the lasso: each print's values, ids of the violation's store.
        printed: Vec<Prints>,
        /// Whether the atoms read TLCGet("level"), which TLC reads of each state of the lasso it
        /// rebuilt at its position, as it names the properties the lasso violates: the caller
        /// names them so.
        is_level_read: bool,
    },
    /// The last state of the trace reaches a tableau node that accepts every behavior, which TLC
    /// stops at as it adds the state: the positions of the properties it names.
    Accepted {
        violated: Vec<usize>,
    },
    NoNextState,
    /// Evaluating the model failed where TLC fails (an assertion, a value of the wrong kind, a
    /// function applied outside its domain): the states lead to where, as `ErrorSite` says.
    Error {
        site: ErrorSite,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorSite {
    /// Computing the initial states; the violation's states are empty.
    Init,
    /// Computing the successors of the trace's last state.
    Next,
    /// Evaluating the invariant at this position of the model's invariants on the trace's last
    /// state, a successor of the state before it.
    Invariant(u32),
    /// Evaluating the action constraint at this position of the model's action constraints on the
    /// trace's last step, to a successor of the state before it that isn't counted as found.
    ActionConstraint(u32),
    /// Evaluating the constraint at this position of the model's constraints on the trace's last
    /// state, a successor of the state before it that isn't counted as found.
    Constraint(u32),
    /// Evaluating the action property at this position of the model's action properties on the
    /// trace's last step, to a successor of the state before it.
    ActionProperty(u32),
    /// Evaluating the constraint at this position of the model's constraints on an initial state,
    /// the violation's one state.
    InitialConstraint(u32),
    /// Evaluating the VIEW as TLC fingerprints an initial state the constraints kept, the
    /// violation's one state.
    InitialView,
    /// Evaluating the invariant at this position of the model's invariants on an initial state,
    /// the violation's one state.
    InitialInvariant(u32),
    /// Evaluating the predicate at this position of the IR's `model.initial_predicates`, which
    /// TLC checks of an initial state after the invariants (its implied inits), on the
    /// violation's one state.
    InitialPredicate(u32),
    /// Evaluating the atom at this position of the IR's `model.atoms` as TLC adds the trace's
    /// last state to the behavior graphs: on that state, or, `is_extra`, on the state after it in
    /// the violation's states, which isn't the trace's: a state predicate's state, or an action's
    /// step's next state.
    Atom { atom: u32, is_extra: bool },
    /// Evaluating the atom at this position of the IR's `model.atoms` as TLC adds an initial
    /// state, the violation's first state, to the behavior graphs, before it checks the state.
    /// TLC then replays the initial states with its call stack, adding those it hadn't found:
    /// `replayed` is the atom that may fail as it adds the first of them that has one, the
    /// violation's second state.
    InitialAtom { atom: u32, replayed: Option<u32> },
    /// Computing the successors of the trace's last state, after which TLC adds the state with
    /// the successors it had to the behavior graphs and fails evaluating the atom at this
    /// position of the IR's `model.atoms`, on the state or, `is_extra`, on the violation's state
    /// after it, as for `Atom`: TLC reports Next's failure and the trace, then the atom's call
    /// stack.
    NextAtom { atom: u32, is_extra: bool },
}

const SUCCESSOR_CHECK_FAILED: &str =
    "a constraint, a VIEW or an action property that fails on a successor";
const INITIAL_VIEW_FAILED: &str = "a VIEW that fails on an initial state";

const INCOMPLETE_SUCCESSOR: &str = "a successor that isn't complete";

/// Why the engine stops at a predicate the configuration names that TLC takes for a state's, as
/// it names a name spelled as a variable, where computing it as a constant reads otherwise than
/// TLC's check in each state (`tla_ir::StartupPredicate::is_state_level`).
const STATE_LEVEL_PREDICATE: &str = "unsupported: a predicate TLC takes for a state's, naming a \
    name spelled as a variable, whose value as a constant TLC would read otherwise";

pub(crate) fn is_engine_limit(reason: &str) -> bool {
    !TLC_FAILURES.contains(&reason)
}

pub(crate) fn is_noted_failure(reason: &str) -> bool {
    !is_engine_limit(reason) || is_replayed_limit(reason)
}

/// Whether the search stopped at a value TLC can't enumerate or count where the engine can't
/// either, and noted the failure for the evaluator of failures to find as TLC does.
pub fn is_replayed_limit(reason: &str) -> bool {
    REPLAYED_LIMITS.contains(&reason)
}

const REPLAYED_LIMITS: &[&str] = &[
    ENUMERATED_INT,
    ENUMERATED_NAT,
    ENUMERATED_STRING,
    ENUMERATED_SEQ,
    "counted the elements of an infinite set",
    "a lazy set too large to count",
    crate::compile::lazy::COLLECTED_PAST_BOUND,
    "an interval too large to build",
    "a power set too large to build",
    "enumerated an infinite set",
    "an enumerated infinite set",
    "enumerated a product of an infinite set",
    "enumerated an operation on infinite sets",
    "enumerated a union with an infinite set",
    "enumerated [D -> R] with R infinite",
    "Warshall of a non-pair",
    "IsFiniteSet of a set TLC may fail to tell finite",
    SEQ_COMPARED,
    crate::compile::builtins::TLC_EVAL_OF_LAZY_FUNCTION,
    tla_values::json::JSON_OF_UNBUILT.0,
    crate::compile::builtins::COLLAPSED_WRITE.0,
    RECORD_COMPARED,
    crate::machine::TOO_DEEP,
    crate::compile::EXCEPT_INCOMPATIBLE_KEY,
    tla_values::store::LAZY_FUNCTION.0,
    crate::compile::IS_A_BAG_OF_LAZY_FUNCTION,
];

/// What comparing a function the store holds as a record with one it doesn't stops with. The
/// store knows a value by its domain, not by the class TLC built it as, and TLC fails only where
/// the receiver of `equals` or `compareTo` is a `RecordValue` and the other value isn't one
/// (`RecordValue.equals`, `RecordValue.compareTo`), which the evaluator of failures knows.
pub(crate) const RECORD_COMPARED: &str = "record compared with a function";

pub(crate) const SEQ_COMPARED: &str = "compared Seq(S) with a non-overridden value";

const TLC_FAILURES: &[&str] = &[
    crate::machine::TRACE_OF_INCOMPLETE_STATE,
    crate::dfid::NO_WORKER.0,
    "a temporal formula in a state",
    "enumerated ANY",
    tla_values::fingerprint::ANY_FINGERPRINT.0,
    tla_values::store::ANY_COMPARISON.0,
    "isEmpty of ANY",
    "size of ANY",
    "@@ of non-functions",
    "BagCardinality of a non-bag",
    "BagOfAll of a literal",
    crate::compile::TEXT_SERIALIZED,
    "SortSeq of a literal",
    "CHOOSE found no element",
    "CHOOSE from a non-set",
    "DOMAIN of a non-function",
    "EXCEPT on a non-function",
    "Head of an empty sequence",
    "IsFiniteSet of a non-set",
    "PickSuccessor of a successor TLC fingerprints incomplete",
    "a PickSuccessor condition that isn't a boolean",
    "RandomElement of the empty set",
    "RandomElement of a value that isn't a finite set",
    "RandomSetOfSubsets of an average that isn't a natural number",
    "RandomSubset of a count that isn't a natural number",
    "RandomSetOfSubsets of an average larger than the base cardinality",
    "RandomSubsetSet of a count that isn't a natural number",
    "RandomSubsetSet of a probability that isn't a string",
    "RandomSubsetSet of a string that isn't a probability",
    "RandomSubsetSet of a value that isn't a finite set",
    "RandomSubsetSet of a count greater than the number of subsets",
    "SortSeq of a non-sequence",
    "SubBag of a non-bag",
    "SubSeq of a non-sequence",
    "SubSeq outside the sequence's domain",
    crate::compile::builtins::ASSERT_ERROR_MESSAGE,
    crate::compile::builtins::TO_TRACE_OF_NON_COUNTER_EXAMPLE,
    crate::compile::builtins::DEFINITION_NOT_EVALUATED,
    crate::compile::builtins::OPDEF_LITERAL_CAST,
    "TLCGet of a key that isn't a natural number",
    "TLCGet of a register TLC hasn't set",
    crate::compile::builtins::TLC_GET_UNKNOWN_KEY,
    crate::compile::builtins::TLC_GET_UNDEFINED_IN_SIMULATION,
    crate::compile::builtins::TLC_CACHE_OF_LITERAL,
    "TLCSet of a key that isn't a natural number",
    "TLCModelValue of a value that isn't a string",
    "Tail of an empty sequence",
    "a CASE condition that isn't a boolean",
    "a SelectSeq test that isn't a boolean",
    "a SelectSeq test that isn't an operator",
    "a SortSeq comparison that isn't a boolean",
    "a conjunct that isn't a boolean",
    "a count that isn't a number",
    "a function over a non-set",
    "a function set of non-sets",
    crate::compile::lazy::INFINITE_DOMAIN,
    crate::compile::lazy::UNSIZED_PRINT,
    "a function set over a non-set domain",
    "a guard that isn't a boolean",
    "a membership in SUBSET of a non-set",
    "a mistyped membership in Int",
    "a mistyped membership in Nat",
    "a mistyped membership in STRING",
    "a mistyped membership in Seq",
    "a mistyped membership in a set of functions",
    "a mistyped membership in a set of records",
    "a mistyped membership in a set of tuples",
    "a mistyped membership in an infinite set",
    "a predicate that isn't a boolean",
    "a product of a non-set",
    "a record set of a non-set",
    "a set with too many elements for TLC 1.7.4",
    tla_values::SET_BOUND_EXCEEDED.0,
    INCOMPLETE_SUCCESSOR,
    NOT_MODEL_VALUES,
    "a symmetry that isn't a set of functions",
    "a symmetry value that isn't a function",
    "a tuple pattern that doesn't match",
    "a tuple pattern with an ambiguous physical class",
    "action composition",
    "an IF condition that isn't a boolean",
    "an action quantified over a non-set",
    "an assertion failed",
    "an initial state that isn't complete",
    "an operator's table applied outside its rows",
    "an operator's table applied to the wrong number of arguments",
    "an unbounded CHOOSE",
    "an unbounded quantifier",
    "applied a function outside its domain",
    "applied a non-function",
    "applied a recursive function outside its domain",
    "concatenation of a string and a sequence",
    "differently typed model values",
    "typed model value",
    "division by zero",
    "a Json conversion of an unsupported physical input class",
    "drew from a value that isn't a set",
    "enumerated a filter of an infinite set",
    "enumerated a non-set",
    crate::compile::INFINITE_BOUND,
    tla_values::store::INTERVAL_KEYS.0,
    tla_values::store::RECORD_KEYS.0,
    "equality of values TLC can't compare",
    "expected a bag",
    "expected a boolean",
    "expected a function",
    "expected a sequence",
    "expected a set",
    "expected an integer",
    "filtered a non-set",
    "integer overflow",
    "mapped a non-set",
    "membership in a non-set",
    "membership of a value TLC can't compare",
    "modulus by a non-positive number",
    "negative exponent",
    "no CASE arm holds",
    "primed variable not assigned",
    "quantified over a non-set",
    "the left side of => isn't a boolean",
    "values TLC can't compare",
    "variable not assigned",
    "zero to the power of zero",
    crate::compile::lazy::SUBSET_OVERFLOW,
    crate::compile::NON_SET_OPERAND,
    crate::compile::builtins::JSON_FILE_NOT_STRING,
    crate::compile::builtins::JSON_FILE_UNREAD,
    crate::compile::builtins::JSON_FILE_UNWRITTEN,
    crate::compile::builtins::ND_JSON_SERIALIZE_NOT_SEQUENCE,
    crate::compile::builtins::JSON_SERIALIZE_NOT_SEQUENCE,
    tla_values::json::JSON_UNPARSED.0,
    tla_values::json::JSON_UNCONVERTED.0,
];

/// The counts of a search that stopped, as TLC reports them.
#[derive(Clone, Copy, Default)]
pub struct StopCounts {
    pub generated: u64,
    pub distinct: u64,
    pub queued: u64,
    pub depth: u64,
    /// After an invariant that fails to evaluate, the expansions' out-degrees, the one TLC was
    /// running among them with the new states it had found, as TLC prints them.
    pub out_degrees: [u64; OUT_DEGREE_BUCKETS],
    /// Whether the stop came as the search expanded the one state it had, its one initial state
    /// or the end of a chain from it, before it found a new successor: where TLC's other workers
    /// had no state to take (`StateQueue.sDequeue`) and no step left to take, so the counts don't
    /// depend on how its workers interleave.
    pub is_lone_expansion: bool,
    /// Whether, with several workers, TLC's others may reach the stop otherwise: the search
    /// stopped not in a lone expansion and with states left on its queue, which TLC's other
    /// workers take and expand as they race the stop (`StateQueue.sDequeue`), or with a state
    /// on the trace that another state of its parent's level also steps to, where the worker
    /// that adds it first, whichever, is its parent in TLC's trace.
    pub is_raced: bool,
    /// Under -dfid, whether the failure came at a level before the last: TLC replays the
    /// expansion on the next level with the call stack kept (`DFIDModelChecker.modelCheckImpl`),
    /// which prints the nested expressions and counts what the replay generates. At level
    /// `DFIDMax` the loop ends first.
    pub is_dfid_replayed: bool,
}

struct Found {
    kind: ViolationKind,
    parent: Option<usize>,
    last: Option<Vec<Id>>,
    fingerprint: Option<u64>,
    random: Option<u64>,
    replayed: Option<Vec<Id>>,
    counts: StopCounts,
}

const LAZY_FUNCTION_HELD: Bail = Bail("unsupported: a state holding a function TLC keeps lazy");
const ONLINE_DECLINED: &str = "the liveness checker declined as the search went";
const STOPPED_STATE_ACCEPTED: &str =
    "a temporal property TLC finds violated as it adds the state it stopped at";
const EXIT_RACED: &str =
    "unsupported: TLCSet(\"exit\", TRUE) outside an invariant with several workers";
const EXIT_AT_STARTUP: &str =
    "unsupported: TLCSet(\"exit\", TRUE) as TLC starts or computes the initial states";
const ONLINE_INITIAL: &str = "TLC's registers in atoms of the initial states";
const ONLINE_LATE: &str = "a late node where the atoms use TLC's registers";
const ONLINE_ACCEPTED: &str = "an accepting node where the atoms use TLC's registers";
const NO_NEXT_STATE: &str = "initial states and no next-state relation";
const GRAPH_TOO_LARGE: &str = "a state graph too large to keep";
const ACCEPTED_EARLY: &str = "a state whose tableau node accepts every behavior";

const ATOM_FAILED: &str = "an atom of the temporal properties that may fail to evaluate";

const OTHER_STEPS: &str = "the actions took other steps than the next-state relation";
const CANCELLED: &str = "the caller cancelled the search";

const MAXIMUM_GRAPH_STATES: usize = 4_000_000;

// How many states the search expands before it first looks for one whose tableau node accepts every
// behavior, and by how much the graph grows from one look to the next: what the looks before
// the last cost together stays under a seventh of it.
const FIRST_ACCEPTANCE_CHECK: usize = 1 << 12;
const ACCEPTANCE_CHECK_GROWTH: usize = 8;

#[derive(Default)]
struct Graph {
    spill: Option<SpillTo>,
    successor_counts: Vec<u32>,
    new_counts: Vec<u32>,
    edge_offsets: Vec<u32>,
    edges: Vec<u32>,
    labels: Option<Vec<u32>>,
    pieces: Option<Vec<u8>>,
    piece_width: usize,
    initial_counts: Vec<u64>,
    reals: Option<Vec<Id>>,
    diameters: Vec<u32>,
    // The counts of the _POSSIBLE predicates once each state was expanded, one after another.
    possible: Vec<i64>,
    partial: Option<usize>,
    stopped: Option<u64>,
}

impl Graph {
    fn for_search(context: &EngineContext, is_labelled: bool, has_keys: bool) -> Self {
        Self {
            edge_offsets: vec![0],
            labels: (is_labelled && context.actions.is_some()).then(Vec::new),
            pieces: (context.piece_width > 0 && !has_keys).then(Vec::new),
            piece_width: context.piece_width,
            reals: has_keys.then(Vec::new),
            ..Self::default()
        }
    }
}

// What the merge of a level takes a candidate for before the fill says: unknown yet.
const FILL_LEFT: u8 = 2;

#[inline(always)]
fn home_slot(fingerprint: u64, shift: u32) -> usize {
    (fingerprint.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> shift) as usize
}

fn parent_index(parent: i32) -> Option<usize> {
    (parent != -1).then_some(parent as u32 as usize)
}

const TOO_MANY_STATES: Bail = Bail("unsupported: more states than fit in a 32-bit trace index");

#[cfg(test)]
thread_local! {
    static TEST_ID_CHUNK_ROWS: Cell<Option<usize>> = const { Cell::new(None) };
}

fn new_id_values(width: usize, spill: Option<&SpillTo>) -> Values {
    #[cfg(test)]
    if let Some(rows) = TEST_ID_CHUNK_ROWS.with(Cell::get) {
        return Values::with_chunk_rows(width, rows, spill);
    }
    Values::new(width, spill)
}

struct States {
    width: usize,
    key_width: Option<usize>,
    stores_keys: bool,
    keeps_full_fingerprints: bool,
    stores_fingerprints: bool,
    releases_fingerprints: bool,
    releases_ids: bool,
    ids: Values,
    keys: Values,
    parents: Values<i32>,
    steps: Values<u32>,
    fingerprints: Values<u64>,
    set: Visited,
    shards: Option<Arc<crate::distributed::Coordinator>>,
    pending_puts: HashSet<u64>,
    local_cache: Option<Box<remote::Cache>>,
    replayed_block: Option<(usize, u64)>,
    order: Vec<usize>,
    is_verified: bool,
    collisions: u64,
    atom_answers: Mutex<Vec<Option<Vec<u8>>>>,
}

impl States {
    fn into_fingerprints(self) -> Box<SearchFingerprints> {
        let count = self.count();
        Box::new(SearchFingerprints {
            count,
            ordered: self.keeps_full_fingerprints.then_some(self.fingerprints),
            visited: (!self.keeps_full_fingerprints || self.set.is_spilled()).then_some(self.set),
        })
    }

    fn stored_key_width(&self) -> Option<usize> {
        self.stores_keys.then_some(self.key_width).flatten()
    }

    fn new(
        ir: &Ir,
        context: &EngineContext,
        settings: &Settings,
        is_symmetric: bool,
        spill: Option<&SpillTo>,
        uses_random: bool,
        releases_ids: bool,
    ) -> Self {
        let order: Vec<usize> = if context.view.is_some() {
            vec![0]
        } else {
            ir.tlc_order.iter().map(|&index| index as usize).collect()
        };
        let key_width = if context.view.is_some() {
            Some(1)
        } else {
            is_symmetric.then_some(context.width)
        };
        let stores_keys = key_width.is_some()
            && (settings.is_fingerprint_verified
                || settings.checkpoint.is_some()
                || settings.recover.is_some()
                || settings.stop_at.is_some()
                || settings.handoff_on_stop
                || settings.state_log.is_some()
                || settings.distributed.is_some());
        let keeps_full_fingerprints = settings.keeps_fingerprint_order
            || settings.is_fingerprint_verified
            || ir.model.is_recording_graph
            || settings.is_dumped
            || settings.is_dot_dumped
            || settings.checkpoint.is_some()
            || settings.stop_at.is_some()
            || settings.state_log.is_some()
            || settings.dfid.is_some()
            || settings.distributed.is_some()
            || settings.recover.is_some();
        // Unkeyed states use the parent's fingerprint in `set_parent` for incremental child
        // fingerprinting, and random specs seed their PRNG from it: keep frontier-only chunks
        // and release expanded levels instead of recomputing per parent.
        let stores_fingerprints = keeps_full_fingerprints || key_width.is_none() || uses_random;
        let releases_fingerprints = !keeps_full_fingerprints && stores_fingerprints;
        Self {
            width: context.width,
            key_width,
            stores_keys,
            keeps_full_fingerprints,
            stores_fingerprints,
            releases_fingerprints,
            releases_ids,
            ids: new_id_values(context.width, spill),
            keys: Values::new(
                if stores_keys {
                    key_width.unwrap_or(0)
                } else {
                    0
                },
                spill,
            ),
            parents: Values::new(1, spill),
            steps: Values::new(usize::from(releases_ids), spill),
            fingerprints: Values::new(usize::from(stores_fingerprints), spill),
            set: Visited::new(
                settings.is_fingerprint_verified
                    || ir.model.is_recording_graph
                    || settings.dfid.is_some()
                    || settings.workers > 1,
                settings.large_region_advice,
                spill,
                settings.fingerprint_bytes,
            ),
            shards: None,
            pending_puts: HashSet::new(),
            local_cache: None,
            replayed_block: None,
            order,
            is_verified: settings.is_fingerprint_verified,
            collisions: 0,
            atom_answers: Mutex::new(Vec::new()),
        }
    }

    #[inline(always)]
    fn count(&self) -> usize {
        self.parents.len()
    }

    fn path_to(&self, index: usize) -> Vec<u32> {
        let mut path = vec![index as u32];
        loop {
            let parent = self.parents.get(*path.last().expect("a state") as usize);
            if parent == -1 {
                break;
            }
            path.push(parent as u32);
        }
        path.reverse();
        path
    }

    fn state(&self, index: u32) -> Cow<'_, [Id]> {
        self.ids.read(index as usize)
    }

    fn key_of(&self, index: usize) -> Cow<'_, [Id]> {
        debug_assert!(self.key_width.is_none() || self.stores_keys);
        match self.key_width {
            Some(_) => self.keys.read(index),
            None => self.ids.read(index),
        }
    }

    fn find(&mut self, key: &[Id], fingerprint: u64) -> Outcome<Result<u32, Slot>> {
        let found = self.set.find(fingerprint)?;
        if self.is_verified
            && let Ok(index) = found
            && *self.key_of(index as usize) != *key
        {
            self.collisions += 1;
        }
        Ok(found)
    }

    fn admission(&mut self, key: &[Id], fingerprint: u64, new: bool) -> Outcome<Result<u32, Slot>> {
        if !self.set.indexed() {
            return Ok(if new { Err(Slot::EMPTY) } else { Ok(0) });
        }
        let found = self.find(key, fingerprint)?;
        if found.is_err() != new {
            return Err(remote::BAD_SHARD);
        }
        Ok(found)
    }

    fn add(
        &mut self,
        state: &[Id],
        key: &[Id],
        fingerprint: u64,
        slot: Slot,
        parent: i32,
        step: u64,
    ) -> Outcome<()> {
        let index = self.count() as u32;
        if self.shards.is_none() || self.set.indexed() {
            self.set.insert(slot, fingerprint, index)?;
        }
        self.push(state, key, fingerprint, parent, step);
        Ok(())
    }

    fn commit_parent(&mut self, shards: &crate::distributed::Coordinator) -> Outcome<()> {
        if !self.pending_puts.is_empty() {
            let committed = self.count() - self.pending_puts.len();
            let batch = self.fingerprints.range(committed..self.count());
            let bits = shards
                .put_fingerprints(&(&self.fingerprints, committed), &batch)
                .map_err(|_| remote::BAD_SHARD)?;
            if !bits.into_iter().all(|new| new) {
                return Err(remote::BAD_SHARD);
            }
            self.pending_puts.clear();
        }
        Ok(())
    }

    fn truncate(&mut self, count: usize) {
        self.ids.truncate(count);
        if self.stores_keys {
            self.keys.truncate(count);
        }
        self.parents.truncate(count);
        if self.releases_ids {
            self.steps.truncate(count);
        }
        if self.stores_fingerprints {
            self.fingerprints.truncate(count);
        }
        let answers = self.atom_answers.get_mut();
        for answers in answers
            .unwrap_or_else(PoisonError::into_inner)
            .iter_mut()
            .flatten()
        {
            answers.truncate(count);
        }
    }

    fn push(&mut self, state: &[Id], key: &[Id], fingerprint: u64, parent: i32, step: u64) {
        self.ids.push(state);
        if self.stores_keys {
            self.keys.push(key);
        }
        self.parents.push_one(parent);
        if self.releases_ids {
            if let Ok(step) = u32::try_from(step) {
                self.steps.push_one(step);
            } else {
                self.releases_ids = false;
                self.steps.push_one(0);
            }
        }
        if self.stores_fingerprints {
            self.fingerprints.push_one(fingerprint);
        }
    }

    fn encode(&self, store: &Store, ids: &[Id], width: usize, count: usize) -> EncodedStates {
        let mut encoder = StateEncoder::new();
        for index in 0..count {
            encoder
                .encode(store, &ids[index * width..(index + 1) * width])
                .expect(
                    "a state compute_key let the search keep, which holds only values that encode",
                );
        }
        encoder.finish()
    }
}

fn share_states(store: &Store, values: &Values, count: usize) -> SharedStates {
    let mut encoder = SharedEncoder::new(store);
    values
        .for_chunks(count, |ids| {
            encoder.encode(store, ids).expect(
                "a state compute_key let the search keep, which holds only values that encode",
            );
            Ok(())
        })
        .expect("in-memory encoding");
    encoder.finish()
}

trait Reached {
    fn key_width(&self) -> Option<usize>;
    fn order(&self) -> &[usize];
    fn count(&self) -> usize;
    fn touch(&self, fingerprint: u64);
    fn find(&mut self, key: &[Id], fingerprint: u64) -> Outcome<Result<u32, Slot>>;
    fn put_initial(&mut self, key: &[Id], fingerprint: u64) -> Outcome<Result<u32, Slot>> {
        self.find(key, fingerprint)
    }
    fn probe_successor(
        &mut self,
        key: &[Id],
        fingerprint: u64,
        _parent: usize,
    ) -> Outcome<Result<u32, Slot>> {
        self.find(key, fingerprint)
    }
    fn add(
        &mut self,
        state: &[Id],
        key: &[Id],
        fingerprint: u64,
        slot: Slot,
        parent: i32,
        step: u64,
    ) -> Outcome<()>;
    fn path(&self, index: usize) -> Vec<Vec<Id>>;
    fn parent(&self, _index: usize) -> Option<i32> {
        None
    }
    fn defers_violation(&mut self, _parent: usize, _fingerprint: u64) -> bool {
        false
    }
    fn claims(&mut self, _fingerprint: u64) -> bool {
        true
    }
    fn worker_cache(&mut self) -> Option<&mut remote::Cache> {
        None
    }
}

impl Reached for States {
    fn worker_cache(&mut self) -> Option<&mut remote::Cache> {
        self.local_cache.as_deref_mut()
    }

    fn key_width(&self) -> Option<usize> {
        self.key_width
    }

    fn parent(&self, index: usize) -> Option<i32> {
        (index < self.parents.len()).then(|| self.parents.get(index))
    }

    fn order(&self) -> &[usize] {
        &self.order
    }

    fn count(&self) -> usize {
        States::count(self)
    }

    #[inline(always)]
    fn touch(&self, fingerprint: u64) {
        self.set.touch(fingerprint);
    }

    #[inline(always)]
    fn find(&mut self, key: &[Id], fingerprint: u64) -> Outcome<Result<u32, Slot>> {
        States::find(self, key, fingerprint)
    }

    fn put_initial(&mut self, key: &[Id], fingerprint: u64) -> Outcome<Result<u32, Slot>> {
        let Some(shards) = &self.shards else {
            return self.find(key, fingerprint);
        };
        let bits = shards
            .put_fingerprints(&(&self.fingerprints, self.count()), &[fingerprint])
            .map_err(|_| remote::BAD_SHARD)?;
        self.admission(key, fingerprint, bits[0])
    }

    fn probe_successor(
        &mut self,
        key: &[Id],
        fingerprint: u64,
        _parent: usize,
    ) -> Outcome<Result<u32, Slot>> {
        let Some(shards) = &self.shards else {
            return self.find(key, fingerprint);
        };
        let committed = self.count() - self.pending_puts.len();
        let seen = self.pending_puts.contains(&fingerprint)
            || shards
                .contains_fingerprint(&(&self.fingerprints, committed), fingerprint)
                .map_err(|_| remote::BAD_SHARD)?;
        self.admission(key, fingerprint, !seen)
    }

    fn add(
        &mut self,
        state: &[Id],
        key: &[Id],
        fingerprint: u64,
        slot: Slot,
        parent: i32,
        step: u64,
    ) -> Outcome<()> {
        if parent != -1 && self.shards.is_some() {
            self.pending_puts.insert(fingerprint);
        }
        States::add(self, state, key, fingerprint, slot, parent, step)
    }

    fn path(&self, index: usize) -> Vec<Vec<Id>> {
        self.path_to(index)
            .into_iter()
            .map(|index| self.state(index).into_owned())
            .collect()
    }
}

struct Search<'r, T, E = Dense> {
    states: T,
    dfid_statuses: Option<crate::dfid::Statuses>,
    dfid_successors: Vec<(u64, (usize, Vec<Id>))>,
    dfid_all_done: bool,
    dfid_all_nonleaf: bool,
    dfid_leaf: bool,
    dfid_batch_size: usize,
    dfid_level: u32,
    reporter: &'r mut dyn Reporter,
    is_distinct_read: bool,
    is_counted: bool,
    is_trace_kept: bool,
    dot: Option<DotLog>,
    expanding_fingerprint: u64,
    is_dot_labelled: bool,
    trace_lists: Vec<Id>,
    is_continued: bool,
    reports_debug_states: bool,
    debug_trace: Arc<[Vec<Id>]>,
    debug_generated: Vec<Vec<Id>>,
    is_dfid: bool,
    startup: Option<Vec<Id>>,
    chosen: Vec<(u32, Id)>,
    generated: u64,
    initial_generated: u64,
    /// TLCGet("stats").initial after a recovery: TLC sets its count of initial states to the
    /// states the checkpoint holds (`numberOfInitialStates = theFPSet.size()`), where the
    /// checkpoint's own check keeps the count of the initial states computed.
    recovered_initial: Option<u64>,
    depth: u64,
    level: u64,
    successors: u64,
    new_states: u64,
    chain_expansions: usize,
    level_first: usize,
    contested: Option<HashSet<usize>>,
    // The claims of a level its threads shared, kept for the next level to clear and reuse.
    spare_claims: Option<Claims>,
    is_contest_tracked: bool,
    is_print_race_tracked: bool,
    expanding: usize,
    current: Vec<Id>,
    successor: Vec<Id>,
    key: Vec<Id>,
    expansion_epoch: u64,
    level_id: Id,
    next_level_id: Id,
    fingerprints: Fingerprints<E>,
    parent: Parent,
    canonicalizer: Option<Canonicalizer>,
    graph: Option<Graph>,
    action: u32,
    checked: Option<Vec<Vec<Id>>>,
    is_pipelined: bool,
    accounts_sharded_blocks: bool,
    probes_block_first: bool,
    // Whether the spec may build a function TLC keeps lazy, which no state may hold: TLC can't
    // fingerprint one.
    is_lambda_built: bool,
    is_picking: bool,
    violation: Option<Found>,
    pending: Vec<Id>,
    pending_fingerprint: Option<u64>,
    pending_pieces: u64,
    possible: Vec<i64>,
    held: Option<Vec<Vec<Printed>>>,
    is_exit_followed: bool,
    // How often the search has reported each warning. TLC prints a warning's message once
    // (`MP.printWarning`), and the first warning of a run once more, since its first message
    // carries the hint to -nowarning: after two reports a warning never prints again.
    warned: HashMap<crate::RuntimeWarning, u32>,
    // Whether a thread marked a value as built as a function, which the others couldn't see: the
    // search shares no level after.
    is_class_raced: bool,
}

impl<'r, T: Reached, E: Entries> Search<'r, T, E> {
    fn new(
        states: T,
        reporter: &'r mut dyn Reporter,
        is_distinct_read: bool,
        is_pipelined: bool,
        polynomial: &'static Polynomial,
    ) -> Search<'r, T, E> {
        let width = states.order().len().max(1);
        Search {
            states,
            dfid_statuses: None,
            dfid_successors: Vec::new(),
            dfid_all_done: true,
            dfid_all_nonleaf: true,
            dfid_leaf: false,
            dfid_batch_size: 0,
            dfid_level: 0,
            reporter,
            is_distinct_read,
            is_counted: false,
            is_trace_kept: false,
            dot: None,
            expanding_fingerprint: 0,
            is_dot_labelled: false,
            trace_lists: Vec::new(),
            is_continued: false,
            reports_debug_states: false,
            debug_trace: Arc::default(),
            debug_generated: Vec::new(),
            is_dfid: false,
            startup: None,
            chosen: Vec::new(),
            generated: 0,
            initial_generated: 0,
            recovered_initial: None,
            depth: 0,
            level: 1,
            successors: 0,
            new_states: 0,
            chain_expansions: 0,
            level_first: 0,
            contested: Some(HashSet::new()),
            spare_claims: None,
            is_contest_tracked: false,
            is_print_race_tracked: false,
            expanding: 0,
            current: Vec::with_capacity(width),
            successor: Vec::with_capacity(width),
            key: Vec::with_capacity(width),
            expansion_epoch: 0,
            level_id: 0,
            next_level_id: 0,
            fingerprints: Fingerprints::with_entries(polynomial),
            parent: Parent::default(),
            canonicalizer: None,
            graph: None,
            action: 0,
            checked: None,
            is_pipelined,
            accounts_sharded_blocks: false,
            probes_block_first: false,
            is_lambda_built: false,
            is_picking: false,
            pending: Vec::with_capacity(width),
            violation: None,
            pending_fingerprint: None,
            pending_pieces: 0,
            possible: Vec::new(),
            held: None,
            is_exit_followed: false,
            warned: HashMap::new(),
            is_class_raced: false,
        }
    }

    fn flush(&mut self, machine: &mut Machine<'_>) {
        let output = std::mem::take(&mut machine.output);
        if let Some(held) = &mut self.held {
            held.push(output);
            return;
        }
        for printed in &output {
            if let Printed::Warning(warning) = printed {
                *self.warned.entry(warning.clone()).or_insert(0) += 1;
            }
            report_printed(self.reporter, &machine.store, printed);
        }
    }

    #[inline(always)]
    fn set_distinct(&self, machine: &mut Machine<'_>, count: usize) -> Outcome<()> {
        if count > u32::MAX as usize {
            return Err(TOO_MANY_STATES);
        }
        if self.is_distinct_read {
            let id = machine.store.int(count as i64)?;
            machine.set_slot(DISTINCT_SLOT, id);
        }
        Ok(())
    }

    // The counts of TLC's model checker where the spec reads them, as its one worker updates
    // them (`ModelChecker.DoInitFunctor.addElement`, `Worker.addElement`): the states generated,
    // the initial ones among them, the distinct states (`theFPSet.size`), those left on the queue
    // (`theStateQueue.size`), and the level of the last state written to the trace, never less
    // than 1 (`TLCTrace.getLevelForReporting`). A state is written as its fingerprint is put,
    // before its checks; an initial state is queued then too, a successor once checked.
    #[inline(always)]
    fn set_counts(
        &self,
        machine: &mut Machine<'_>,
        distinct: usize,
        queued: usize,
        written_level: u64,
    ) -> Outcome<()> {
        if !self.is_counted {
            return Ok(());
        }
        self.write_counts(machine, distinct, queued, written_level)
    }

    fn write_counts(
        &self,
        machine: &mut Machine<'_>,
        distinct: usize,
        queued: usize,
        written_level: u64,
    ) -> Outcome<()> {
        self.set_distinct(machine, distinct)?;
        for (slot, count) in [
            (crate::compile::GENERATED_SLOT, self.generated),
            (
                crate::compile::INITIAL_SLOT,
                self.recovered_initial.unwrap_or(self.initial_generated),
            ),
            (crate::compile::QUEUE_SLOT, queued as u64),
            (
                crate::compile::DIAMETER_SLOT,
                self.depth.max(written_level).max(1),
            ),
        ] {
            let id = machine
                .store
                .int(i64::try_from(count).map_err(|_| Bail("integer overflow"))?)?;
            machine.set_slot(slot, id);
        }
        Ok(())
    }

    fn compute_key(
        &mut self,
        machine: &mut Machine<'_>,
        context: &EngineContext,
        is_successor: bool,
    ) -> Outcome<u64> {
        // Where the key is a VIEW, the state itself isn't fingerprinted, which would refuse it;
        // every state the search keeps is one the transfer encoding can write. A function the
        // engine keeps lazy where TLC applies it may reach any state.
        if init::holds_lazy(machine, context, self.is_lambda_built) {
            return Err(LAZY_FUNCTION_HELD);
        }
        if self.states.key_width().is_none() {
            let (store, order) = (&machine.store, self.states.order());
            return Ok(if is_successor {
                self.fingerprints.get_child(
                    store,
                    &mut self.parent,
                    &self.current,
                    &self.successor,
                    order,
                )?
            } else {
                self.fingerprints
                    .get_state(store, machine.current(), order)?
            });
        }
        self.key.clear();
        self.key.extend_from_slice(machine.current());
        if let Some(canonicalizer) = &mut self.canonicalizer {
            canonicalizer.canonicalize(&mut machine.store, &mut self.key)?;
        }
        if let Some(view) = &context.view {
            let value = if self.canonicalizer.is_some() {
                let epoch = machine.epoch();
                let state = machine.current().to_vec();
                machine.set_current(&self.key, 0);
                let value = view(machine);
                machine.set_current(&state, epoch);
                value?
            } else {
                view(machine)?
            };
            self.key.clear();
            self.key.push(value);
        }
        self.fingerprints
            .get_state(&machine.store, &self.key, self.states.order())
    }

    fn dfid_init(
        &mut self,
        machine: &mut Machine<'_>,
        context: &EngineContext,
        generated: &mut usize,
    ) -> Outcome<()> {
        let mut initial = Vec::new();
        (context.init)(machine, &mut |machine: &mut Machine<'_>| {
            machine.is_before_initial_state = false;
            initial.push(machine.current().to_vec());
            Ok(())
        })?;
        machine.is_before_initial_state = false;
        *generated = initial.len();
        for state in initial {
            let epoch = machine.next_epoch();
            machine.set_current(&state, epoch);
            self.visit_initial(machine, context)?;
        }
        Ok(())
    }

    fn visit_initial(&mut self, machine: &mut Machine<'_>, context: &EngineContext) -> Outcome<()> {
        let count = self.initial_generated;
        if count > 1 && count.is_power_of_two() {
            if machine.output.is_empty() {
                self.reporter.initial_states_progress(count);
            } else {
                machine.output.push(Printed::InitialStates(count));
            }
        }
        if machine.current().contains(&UNASSIGNED) {
            return Err(Bail("an initial state that isn't complete"));
        }
        if self.reports_debug_states {
            self.reporter
                .debug_state(&machine.store, machine.current(), None);
        }
        if let Some(debugger) = machine.debugger() {
            self.debug_generated.push(machine.current().to_vec());
            debugger.state(&machine.live(), machine.current(), &[]);
        }
        let one = machine.store.int(1)?;
        machine.set_slot(LEVEL_SLOT, one);
        self.generated += 1;
        self.initial_generated += 1;
        let count = self.states.count();
        self.set_counts(machine, count, count, 1)?;
        let mut is_in_model = true;
        for (position, constraint) in context.constraints.iter().enumerate() {
            match crate::context::holds(machine, &constraint.eval) {
                Ok(true) => {}
                Ok(false) => {
                    is_in_model = false;
                    break;
                }
                Err(bail) => {
                    let site = ErrorSite::InitialConstraint(context.constraint_owners[position]);
                    let distinct = self.states.count() as u64;
                    return Err(self.note_initial_error(machine, site, distinct, bail));
                }
            }
        }
        if is_in_model {
            count_possible(machine, &context.possible, false, &mut self.possible)?;
        }
        let found = if is_in_model {
            // TLC reports a VIEW that fails on an initial state as it fingerprints the state
            // (DoInitFunctor.addElement), after the constraints held. Under SYMMETRY it evaluates
            // the VIEW of the state's least permutation, which the replay doesn't build.
            let fingerprint = match self.compute_key(machine, context, false) {
                Ok(fingerprint) => fingerprint,
                Err(bail)
                    if is_engine_limit(bail.0)
                        || (context.view.is_none()
                            && bail == tla_values::fingerprint::ANY_FINGERPRINT) =>
                {
                    return Err(bail);
                }
                Err(bail) if self.canonicalizer.is_none() && context.view.is_some() => {
                    let distinct = self.states.count() as u64;
                    return Err(self.note_initial_error(
                        machine,
                        ErrorSite::InitialView,
                        distinct,
                        bail,
                    ));
                }
                Err(_) => return Err(Bail(INITIAL_VIEW_FAILED)),
            };
            let key = self
                .states
                .key_width()
                .map_or(machine.current(), |_| &self.key);
            Some((fingerprint, self.states.put_initial(key, fingerprint)?))
        } else {
            None
        };
        if let (Some(dot), Some((fingerprint, Err(_)))) = (&mut self.dot, found) {
            dot.writes.push(DotWrite::Initial {
                fingerprint,
                state: machine.current().to_vec(),
            });
            if dot.writes.len() == 1 && !machine.program.holds_collapsed() {
                self.reporter
                    .first_dot_state(&machine.store, dot)
                    .map_err(Bail)?;
            }
        }
        if !matches!(found, Some((_, Ok(_)))) {
            if is_in_model {
                self.set_distinct(machine, self.states.count() + 1)?;
                self.set_counts(machine, count + 1, count + 1, 1)?;
            }
            // DFID inserts the fingerprint before checking properties. Its replay skips that state.
            let note_property_error = |search: &mut Self, machine: &Machine<'_>, site, bail| {
                let distinct = (search.states.count() + usize::from(is_in_model)) as u64;
                if bail == crate::dfid::NO_WORKER
                    && let Some((fingerprint, Err(slot))) = found
                {
                    let step = search.initial_generated - 1;
                    search.states.add(
                        machine.current(),
                        &search.key,
                        fingerprint,
                        slot,
                        -1,
                        step,
                    )?;
                }
                Err(search.note_initial_error(machine, site, distinct, bail))
            };
            let mut failing = None;
            let mut violated_owner = None;
            for (position, invariant) in context.initial_invariants.iter().enumerate() {
                let owner = context.initial_invariant_owners[position];
                if violated_owner == Some(owner) {
                    continue;
                }
                let held = crate::context::holds(machine, invariant);
                if let Ok(false) = held
                    && let Some(sites) = &context.debug_sites
                {
                    sites.invariants[owner].violation(machine, true);
                }
                match held {
                    Ok(true) => {}
                    // TLC goes on past each invariant an initial state violates
                    // (ModelChecker.DoInitFunctor).
                    Ok(false) if self.is_continued => {
                        violated_owner = Some(owner);
                        let states = vec![machine.current().to_vec()];
                        let kind = Continued::InitialInvariant(owner);
                        self.report_continued(machine, context, kind, states, None)?;
                    }
                    Ok(false) => {
                        failing = Some(position);
                        break;
                    }
                    Err(bail) => {
                        let owner = context.initial_invariant_owners[position] as u32;
                        let site = ErrorSite::InitialInvariant(owner);
                        return note_property_error(self, machine, site, bail);
                    }
                }
            }
            if let Some(failing) = failing {
                self.violation = Some(Found {
                    kind: ViolationKind::InitialInvariant(
                        context.initial_invariant_owners[failing],
                    ),
                    parent: None,
                    last: Some(machine.current().to_vec()),
                    fingerprint: None,
                    random: None,
                    replayed: None,
                    counts: StopCounts {
                        distinct: count as u64 + u64::from(is_in_model),
                        ..StopCounts::default()
                    },
                });
                return Err(Bail("an invariant violated in an initial state"));
            }
            for (position, predicate) in context.initial_predicates.iter().enumerate() {
                match crate::context::holds(machine, predicate) {
                    Ok(true) => {}
                    Ok(false) => {
                        if let Some(sites) = &context.debug_sites {
                            sites.initial_predicates[position].violation(machine, true);
                        }
                        self.violation = Some(Found {
                            kind: ViolationKind::InitialPredicate(position),
                            parent: None,
                            last: Some(machine.current().to_vec()),
                            fingerprint: None,
                            random: None,
                            replayed: None,
                            counts: StopCounts {
                                distinct: count as u64 + u64::from(is_in_model),
                                ..StopCounts::default()
                            },
                        });
                        return Err(Bail("a property violated in an initial state"));
                    }
                    Err(bail) => {
                        let site = ErrorSite::InitialPredicate(position as u32);
                        return note_property_error(self, machine, site, bail);
                    }
                }
            }
            if let Some((fingerprint, Err(slot))) = found {
                let step = self.initial_generated - 1;
                self.states
                    .add(machine.current(), &self.key, fingerprint, slot, -1, step)?;
                if let Some(graph) = &mut self.graph {
                    graph.initial_counts.push(self.initial_generated);
                }
                self.depth = 1;
            }
        }
        let zero = machine.store.int(0)?;
        machine.set_slot(LEVEL_SLOT, zero);
        Ok(())
    }

    // The behavior up to the state the search expands, for TLCExt's Trace: TLC's trace of the
    // state (`getTraceInfo`), the parents the state was first found by, and the state. The search
    // keeps it as a list of pairs, each the list of the state's parent and the state's record, made
    // once as it expands the state, whose parent it expanded first; `Machine::trace` makes the
    // tuple only where Trace is evaluated.
    fn keep_trace(&mut self, machine: &mut Machine<'_>) {
        let prefix = self
            .states
            .parent(self.expanding)
            .and_then(parent_index)
            .and_then(|index| self.trace_lists.get(index).copied())
            .unwrap_or(tla_values::store::EMPTY_TUPLE);
        let record = machine.state_record(&self.current);
        let behavior = machine.store.tuple_of(&[prefix, record]);
        if self.trace_lists.len() <= self.expanding {
            self.trace_lists
                .resize(self.expanding + 1, tla_values::store::EMPTY_TUPLE);
        }
        self.trace_lists[self.expanding] = behavior;
        machine.set_slot(TRACE_SLOT, behavior);
        machine.trace_epoch = Some(self.expansion_epoch);
    }

    fn set_expanded_current(&self, machine: &mut Machine<'_>) {
        machine.set_current(&self.current, self.expansion_epoch);
        machine.set_slot(LEVEL_SLOT, self.level_id);
    }

    fn swap_successor(&self, machine: &mut Machine<'_>, epoch: u64, level: Id) {
        std::mem::swap(&mut machine.cur, &mut machine.next);
        machine.epoch = epoch;
        machine.set_slot(LEVEL_SLOT, level);
    }

    fn visit_successor(
        &mut self,
        machine: &mut Machine<'_>,
        context: &EngineContext,
    ) -> Outcome<()> {
        if self.reports_debug_states && !machine.next().contains(&UNASSIGNED) {
            self.reporter
                .debug_state(&machine.store, machine.next(), Some(machine.current()));
        }
        if let Some(debugger) = machine.debugger()
            && !machine.next().contains(&UNASSIGNED)
        {
            self.debug_generated.push(machine.next().to_vec());
            debugger.state(&machine.live(), machine.next(), &self.debug_trace);
        }
        if !self.is_pipelined {
            return self.check_successor(machine, context, None);
        }
        if machine.next().contains(&UNASSIGNED) {
            return Err(Bail(INCOMPLETE_SUCCESSOR));
        }
        let fingerprint = self.fingerprints.get_child(
            &machine.store,
            &mut self.parent,
            &self.current,
            machine.next(),
            self.states.order(),
        )?;
        self.states.touch(fingerprint);
        self.check_pending(machine, context)?;
        self.pending.clear();
        self.pending.extend_from_slice(machine.next());
        self.pending_fingerprint = Some(fingerprint);
        self.pending_pieces = machine.piece_bits;
        Ok(())
    }

    fn check_pending(&mut self, machine: &mut Machine<'_>, context: &EngineContext) -> Outcome<()> {
        let Some(fingerprint) = self.pending_fingerprint.take() else {
            return Ok(());
        };
        std::mem::swap(&mut machine.next, &mut self.pending);
        std::mem::swap(&mut machine.piece_bits, &mut self.pending_pieces);
        let result = self.check_successor(machine, context, Some(fingerprint));
        std::mem::swap(&mut machine.piece_bits, &mut self.pending_pieces);
        std::mem::swap(&mut machine.next, &mut self.pending);
        result
    }

    fn report_continued(
        &mut self,
        machine: &mut Machine<'_>,
        context: &EngineContext,
        kind: Continued,
        states: Vec<Vec<Id>>,
        random: Option<u64>,
    ) -> Outcome<()> {
        if self.startup.is_none() {
            self.startup = Some(startup_values(machine, context)?);
            self.chosen = chosen_values(machine, context);
        }
        if machine
            .output
            .iter()
            .any(|event| matches!(event, Printed::Warning(_)))
        {
            self.flush(machine);
        }
        self.reporter.continued(ContinuedTrace {
            is_dfid: self.is_dfid,
            holds_collapsed: machine.program.holds_collapsed(),
            kind,
            states,
            store: &machine.store,
            startup: self.startup.as_deref().unwrap_or_default(),
            chosen: &self.chosen,
            startup_random: machine.startup_random,
            random,
            registers: &machine.registers,
        });
        Ok(())
    }

    // The counts TLC prints where a step from the state being expanded stops the search: TLC
    // counts the step's state as found before it checks it.
    fn stop_counts(&self, is_new: bool) -> StopCounts {
        let count = self.states.count() as u64;
        StopCounts {
            generated: self.generated,
            distinct: count + u64::from(is_new),
            queued: count - self.expanding as u64 - 1,
            depth: if is_new {
                self.depth.max(self.level + 1)
            } else {
                self.depth
            },
            ..StopCounts::default()
        }
    }

    fn is_lone_expansion(&self) -> bool {
        self.expanding == self.chain_expansions && self.states.count() == self.expanding + 1
    }

    fn is_trace_contested(&self, last: usize) -> bool {
        let Some(contested) = &self.contested else {
            return true;
        };
        let mut state = last as u32;
        while state != u32::MAX {
            if contested.contains(&(state as usize)) {
                return true;
            }
            let Some(parent) = self.states.parent(state as usize) else {
                return true;
            };
            state = parent as u32;
        }
        false
    }

    // Where TLCSet("exit", TRUE) ran as the worker expands a state, it finishes the state, every
    // successor counted and checked, then finds the queue finished (`ModelChecker.stop`).
    // TLC's other workers race the stop, each finishing the state it expands, which one thread
    // doesn't follow.
    fn check_exit_followed(&mut self, machine: &Machine<'_>) -> Outcome<()> {
        if machine.registers.is_exit && !self.is_exit_followed {
            if machine.program.workers > 1 {
                return Err(Bail(EXIT_RACED));
            }
            self.is_exit_followed = true;
        }
        Ok(())
    }

    // Whether every action constraint holds of the step to the successor. TLC reports one that
    // fails to evaluate with the trace to the successor, which it hasn't counted as found
    // (`Worker.addElement`, `ModelChecker.doNextFailed`).
    #[inline(always)]
    fn holds_action_constraints(
        &mut self,
        machine: &mut Machine<'_>,
        context: &EngineContext,
    ) -> Outcome<bool> {
        if context.action_constraints.is_empty() {
            return Ok(true);
        }
        self.holds_each_action_constraint(machine, context)
    }

    fn holds_each_action_constraint(
        &mut self,
        machine: &mut Machine<'_>,
        context: &EngineContext,
    ) -> Outcome<bool> {
        for (position, constraint) in context.action_constraints.iter().enumerate() {
            match crate::context::holds(machine, constraint) {
                Ok(true) => {}
                Ok(false) => return Ok(false),
                Err(bail) => {
                    if self.violation.is_none() && !self.is_continued && is_noted_failure(bail.0) {
                        self.violation = Some(Found {
                            kind: ViolationKind::Error {
                                site: ErrorSite::ActionConstraint(position as u32),
                            },
                            parent: Some(self.expanding),
                            last: Some(self.successor.clone()),
                            fingerprint: None,
                            random: None,
                            replayed: None,
                            counts: StopCounts {
                                depth: self.depth.max(1),
                                is_lone_expansion: self.is_lone_expansion(),
                                ..self.stop_counts(false)
                            },
                        });
                    }
                    return Err(bail);
                }
            }
        }
        Ok(true)
    }

    fn check_successor(
        &mut self,
        machine: &mut Machine<'_>,
        context: &EngineContext,
        known: Option<u64>,
    ) -> Outcome<()> {
        if machine.next().contains(&UNASSIGNED) {
            return Err(Bail(INCOMPLETE_SUCCESSOR));
        }
        // TLC reports a constraint, a VIEW or an action property that fails to evaluate with the
        // successor in its trace (Worker.addElement), which no site here stands for: the failure
        // of an invariant is noted where it is found.
        self.check_complete_successor(machine, context, known)
            .map_err(|bail| {
                if self.violation.is_none() && !is_engine_limit(bail.0) {
                    Bail(SUCCESSOR_CHECK_FAILED)
                } else {
                    bail
                }
            })
    }

    fn check_complete_successor(
        &mut self,
        machine: &mut Machine<'_>,
        context: &EngineContext,
        mut known: Option<u64>,
    ) -> Outcome<()> {
        self.check_exit_followed(machine)?;
        if let Some(checked) = &self.checked
            && checked.get(self.successors as usize).map(Vec::as_slice) != Some(machine.next())
        {
            return Err(Bail(OTHER_STEPS));
        }
        self.successors += 1;
        self.generated += 1;
        let count = self.states.count();
        self.set_counts(machine, count, count.saturating_sub(self.expanding + 1), 1)?;
        self.successor.clear();
        self.successor.extend_from_slice(machine.next());
        let successor_epoch = machine.next_epoch();
        self.swap_successor(machine, successor_epoch, self.next_level_id);
        // Distributed TLC probes SimpleCache on each raw successor before testing constraints.
        if !self.probes_block_first && self.states.worker_cache().is_some() {
            let fingerprint = match known {
                Some(fingerprint) => fingerprint,
                None => self.compute_key(machine, context, true)?,
            };
            if self
                .states
                .worker_cache()
                .expect("the remote cache")
                .observe(fingerprint)
            {
                self.swap_successor(machine, self.expansion_epoch, self.level_id);
                return Ok(());
            }
            known = Some(fingerprint);
        }
        // The state being expanded is in the model, so each constraint held of it. TLC reports
        // one that fails to evaluate as it does an action constraint (`Worker.addElement`).
        let is_state_in_model = first_failing_changed(
            machine,
            &context.constraints,
            &self.successor,
            &self.current,
        )
        .map(|failing| failing.is_none())
        .map_err(|(position, bail)| {
            if self.violation.is_none() && !self.is_continued && !is_engine_limit(bail.0) {
                self.violation = Some(Found {
                    kind: ViolationKind::Error {
                        site: ErrorSite::Constraint(context.constraint_owners[position]),
                    },
                    parent: Some(self.expanding),
                    last: Some(self.successor.clone()),
                    fingerprint: None,
                    random: None,
                    replayed: None,
                    counts: StopCounts {
                        depth: self.depth.max(1),
                        is_lone_expansion: self.is_lone_expansion(),
                        ..self.stop_counts(false)
                    },
                });
            }
            bail
        })
        .and_then(|is_state_in_model| {
            if is_state_in_model {
                count_possible(machine, &context.possible, false, &mut self.possible)?;
            }
            Ok(is_state_in_model)
        });
        self.swap_successor(machine, self.expansion_epoch, self.level_id);
        let is_in_model = is_state_in_model? && {
            // TLC's PickSuccessor uses the seen-state fingerprint, including VIEW or SYMMETRY.
            if self.is_picking {
                self.swap_successor(machine, successor_epoch, self.next_level_id);
                let fingerprint =
                    known.map_or_else(|| self.compute_key(machine, context, true), Ok);
                self.swap_successor(machine, self.expansion_epoch, self.level_id);
                let fingerprint = fingerprint?;
                known = Some(fingerprint);
                let key = self
                    .states
                    .key_width()
                    .map_or(&self.successor, |_| &self.key);
                machine.is_successor_seen = Some(self.states.find(key, fingerprint)?.is_ok());
            }
            let holds = self.holds_action_constraints(machine, context);
            machine.is_successor_seen = None;
            holds?
        };
        // TLC fingerprints a successor, which evaluates the VIEW, only where it is in the model
        // (Worker.addElement).
        let fingerprint = match known {
            Some(fingerprint) => Some(fingerprint),
            None if is_in_model => {
                self.swap_successor(machine, successor_epoch, self.next_level_id);
                let fingerprint = self.compute_key(machine, context, true);
                self.swap_successor(machine, self.expansion_epoch, self.level_id);
                Some(fingerprint?)
            }
            None => None,
        };
        if is_in_model {
            count_possible(machine, &context.possible, true, &mut self.possible)?;
        }
        let found = match fingerprint {
            Some(fingerprint) if is_in_model => {
                let key = self
                    .states
                    .key_width()
                    .map_or(&self.successor, |_| &self.key);
                Some(
                    self.states
                        .probe_successor(key, fingerprint, self.expanding)?,
                )
            }
            _ => None,
        };
        if let (Some(dot), Some(to), Some(found)) = (&mut self.dot, fingerprint, found) {
            let is_new = found.is_err();
            dot.writes.push(DotWrite::Step {
                from: self.expanding_fingerprint,
                level: self.level,
                to,
                state: is_new.then(|| self.successor.clone()),
                action: self.is_dot_labelled.then_some(self.action),
            });
        }
        if let (Some(statuses), Some(fp)) =
            (&mut self.dfid_statuses, fingerprint.filter(|_| is_in_model))
        {
            let status = statuses.insert(fp);
            self.dfid_all_done &= crate::dfid::Statuses::is_done(status);
            self.dfid_all_nonleaf &= !statuses.leaf(status);
            if !statuses.completed(status) {
                let index = match found.expect("in-model fingerprint") {
                    Ok(index) => index as usize,
                    Err(_) => self.states.count(),
                };
                self.dfid_successors
                    .push((fp, (index, self.successor.clone())));
            }
        }
        let is_new = matches!(found, Some(Err(_)));
        if is_new {
            let count = self.states.count();
            self.set_distinct(machine, count + 1)?;
            self.set_counts(
                machine,
                count + 1,
                count.saturating_sub(self.expanding + 1),
                self.level + 1,
            )?;
        }
        if let (true, Some(Ok(index)), Some(contested)) =
            (self.is_contest_tracked, found, &mut self.contested)
        {
            let index = index as usize;
            if let Some(parent) = self.states.parent(index).and_then(parent_index)
                && parent != self.expanding
                && parent >= self.level_first
            {
                contested.insert(index);
            }
        }
        self.check_exit_followed(machine)?;
        if !is_in_model || is_new && fingerprint.is_none_or(|new| self.states.claims(new)) {
            self.swap_successor(machine, successor_epoch, self.next_level_id);
            let failing = if self.is_continued || self.dfid_statuses.is_some() {
                crate::context::first_failing(machine, &context.invariants)
            } else {
                first_failing_changed(machine, &context.invariants, &self.successor, &self.current)
            };
            if let Ok(Some(position)) = failing
                && let Some(sites) = &context.debug_sites
            {
                sites.invariants[context.invariant_owners[position]].violation(machine, false);
            }
            self.swap_successor(machine, self.expansion_epoch, self.level_id);
            // TLC's main thread, woken by the stop, may print its progress as the worker goes
            // on, or not, as the threads race: the binary prints none.
            if machine.registers.is_exit {
                self.is_exit_followed = true;
            }
            let failed = match failing {
                Ok(None) => None,
                // TLC reports the first invariant a state violates and goes on (Worker.java).
                Ok(Some(failing)) if self.is_continued => {
                    let mut states = self.states.path(self.expanding);
                    states.push(self.successor.clone());
                    let kind = Continued::Invariant(context.invariant_owners[failing]);
                    let random = Some(machine.random.state());
                    self.report_continued(machine, context, kind, states, random)?;
                    if self.is_dfid {
                        if let (Some(Err(slot)), Some(fingerprint)) = (found, fingerprint) {
                            self.states.add(
                                &self.successor,
                                &self.key,
                                fingerprint,
                                slot,
                                self.expanding as i32,
                                self.successors - 1,
                            )?;
                            self.new_states += 1;
                            self.depth = self.level + 1;
                        }
                        return Ok(());
                    }
                    None
                }
                Ok(Some(failing)) => {
                    self.violation = Some(Found {
                        kind: ViolationKind::Invariant(context.invariant_owners[failing]),
                        parent: Some(self.expanding),
                        last: Some(self.successor.clone()),
                        fingerprint: None,
                        random: Some(machine.random.state()),
                        replayed: None,
                        counts: self.stop_counts(is_new),
                    });
                    Some(Bail("an invariant violated"))
                }
                Err((failing, bail)) => {
                    if is_noted_failure(bail.0) {
                        self.violation = Some(Found {
                            kind: ViolationKind::Error {
                                site: ErrorSite::Invariant(
                                    context.invariant_owners[failing] as u32,
                                ),
                            },
                            parent: Some(self.expanding),
                            last: Some(self.successor.clone()),
                            fingerprint: fingerprint.filter(|_| is_new),
                            random: None,
                            replayed: None,
                            counts: StopCounts {
                                // TLC counts the new state before it checks the invariants. The
                                // search loop adds the expansions it completed.
                                out_degrees: std::array::from_fn(|bucket| {
                                    let new_states = self.new_states + u64::from(is_new);
                                    let failing = (new_states as usize).min(OUT_DEGREE_BUCKETS - 1);
                                    u64::from(bucket == failing)
                                }),
                                ..self.stop_counts(is_new)
                            },
                        });
                    }
                    Some(bail)
                }
            };
            if let Some(bail) = failed {
                let is_deferred = is_new
                    && fingerprint.is_some_and(|fingerprint| {
                        self.states.defers_violation(self.expanding, fingerprint)
                    });
                if !is_deferred {
                    // TLC put the successor in the state's set of successors before it checked
                    // it, which the liveness checker reads where it places what TLC prints.
                    if self.held.is_some() && is_in_model {
                        self.record_step(machine, found);
                        self.note_stopped(fingerprint);
                    }
                    return Err(bail);
                }
            }
        }
        if is_in_model {
            self.record_step(machine, found);
        }
        for (position, (action, unchanged)) in context.action_properties.iter().enumerate() {
            let checked = crate::context::holds(machine, action).and_then(|holds| {
                if holds {
                    Ok(true)
                } else {
                    crate::context::holds(machine, unchanged)
                }
            });
            if self.is_dfid && checked.as_ref().is_err_and(|bail| !is_engine_limit(bail.0)) {
                self.violation = Some(Found {
                    kind: ViolationKind::ActionProperty(position),
                    parent: Some(self.expanding),
                    last: Some(self.successor.clone()),
                    fingerprint: fingerprint.filter(|_| is_new),
                    random: None,
                    replayed: None,
                    counts: self.stop_counts(is_new),
                });
            } else if !self.is_continued
                && checked.as_ref().is_err_and(|bail| !is_engine_limit(bail.0))
            {
                // TLC reports an action property that fails to evaluate as it does an invariant,
                // with the successor it put in its set of fingerprints (`doNextCheckImplied`,
                // `doNextEvalFailed`).
                self.violation = Some(Found {
                    kind: ViolationKind::Error {
                        site: ErrorSite::ActionProperty(position as u32),
                    },
                    parent: Some(self.expanding),
                    last: Some(self.successor.clone()),
                    fingerprint: fingerprint.filter(|_| is_new),
                    random: None,
                    replayed: None,
                    counts: StopCounts {
                        is_lone_expansion: self.is_lone_expansion(),
                        ..self.stop_counts(is_new)
                    },
                });
            }
            if !checked? {
                if let Some(sites) = &context.debug_sites {
                    sites.action_properties[position].action_violation(machine);
                }
                // TLC reports the first action property a step violates, and stops or, under
                // -continue, goes on (Worker.doNextCheckImplied).
                if self.is_continued {
                    let mut states = self.states.path(self.expanding);
                    states.push(self.successor.clone());
                    let kind = Continued::ActionProperty(position);
                    let random = Some(machine.random.state());
                    self.report_continued(machine, context, kind, states, random)?;
                    break;
                }
                self.violation = Some(Found {
                    kind: ViolationKind::ActionProperty(position),
                    parent: Some(self.expanding),
                    last: Some(self.successor.clone()),
                    fingerprint: None,
                    random: Some(machine.random.state()),
                    replayed: None,
                    counts: self.stop_counts(is_new),
                });
                // TLC checks an action property on every step, to a successor seen or not
                // (`Worker.doNextCheckImplied`), so the step violates it whichever thread found
                // the successor's key first, and the search stops at this state on any thread.
                if self.held.is_some() && is_in_model && is_new {
                    self.note_stopped(fingerprint);
                }
                return Err(Bail("an action property violated"));
            }
        }
        if let (Some(Err(slot)), Some(fingerprint)) = (found, fingerprint) {
            self.states.add(
                &self.successor,
                &self.key,
                fingerprint,
                slot,
                self.expanding as i32,
                self.successors - 1,
            )?;
            self.new_states += 1;
            self.depth = self.level + 1;
            machine.is_print_raced |= self.is_print_race_tracked;
        }
        Ok(())
    }
}

impl<T: Reached, E: Entries> Search<'_, T, E> {
    // TLC dumps only newly discovered states, excluding those loaded from the checkpoint.
    fn recovered(&self) -> usize {
        self.recovered_initial.unwrap_or(0) as usize
    }

    #[inline(always)]
    fn record_step(&mut self, machine: &Machine<'_>, found: Option<Result<u32, Slot>>) {
        if self.graph.is_some() {
            self.record_step_in_graph(machine, found);
        }
    }

    fn record_step_in_graph(&mut self, machine: &Machine<'_>, found: Option<Result<u32, Slot>>) {
        let Some(graph) = &mut self.graph else {
            return;
        };
        graph.edges.push(match found {
            Some(Ok(index)) => index,
            _ => self.states.count() as u32,
        });
        if let Some(labels) = &mut graph.labels {
            labels.push(self.action);
        }
        if let Some(pieces) = &mut graph.pieces {
            pieces.extend_from_slice(&machine.piece_bits.to_le_bytes()[..graph.piece_width]);
        }
        if let Some(reals) = &mut graph.reals {
            reals.extend_from_slice(&self.successor);
        }
    }

    fn note_stopped(&mut self, fingerprint: Option<u64>) {
        if let Some(graph) = &mut self.graph {
            graph.stopped = fingerprint;
        }
    }

    fn expand(
        &mut self,
        machine: &mut Machine<'_>,
        context: &EngineContext,
        fingerprint: Option<u64>,
        actions: Option<&[Step]>,
        is_live_checked: bool,
        check_deadlock: bool,
    ) -> Outcome<()> {
        machine.next.clear();
        machine.next.resize(self.current.len(), UNASSIGNED);
        machine.reset_assigned();
        self.new_states = 0;
        self.successors = 0;
        self.dfid_successors.clear();
        self.dfid_all_done = true;
        self.dfid_all_nonleaf = true;
        self.expansion_epoch = machine.next_epoch();
        self.expanding_fingerprint = fingerprint.unwrap_or(0);
        if let Some(debugger) = machine.debugger() {
            self.debug_generated.clear();
            self.debug_trace = self.states.path(self.expanding).into();
            debugger.trace(&machine.live(), Arc::clone(&self.debug_trace));
        }
        if self.is_trace_kept {
            self.keep_trace(machine);
        }
        self.level_id = machine.store.int(self.level as i64)?;
        self.next_level_id = machine.store.int(self.level as i64 + 1)?;
        // TLC's main thread finds the initial states and enqueues them all before its workers
        // start (`ModelChecker.doInit`). A worker that takes a state while the queue holds
        // another, or once it enqueued a successor (`Worker.addElement`), runs alongside another
        // that takes that state. Where the queue held no other state and the worker enqueued none
        // yet, every state found before was expanded, so no other worker has a state to expand.
        machine.is_print_raced =
            self.is_print_race_tracked && self.states.count() > self.expanding + 1;
        machine.is_worker_evaluating = self.is_print_race_tracked;
        self.set_expanded_current(machine);
        machine.begin_evaluation();
        let generation = machine.begin_generation(false);
        let count = self.states.count();
        self.set_counts(machine, count, count.saturating_sub(self.expanding + 1), 1)?;
        if let Some(fingerprint) = fingerprint {
            machine.seed_random(fingerprint);
        }
        machine.set_slot(NEXT_LEVEL_SLOT, self.next_level_id);
        if self.states.key_width().is_none() {
            let fingerprint = match fingerprint {
                Some(fingerprint) => fingerprint,
                None => self.fingerprints.get_state(
                    &machine.store,
                    &self.current,
                    self.states.order(),
                )?,
            };
            self.fingerprints.set_parent(
                &machine.store,
                &self.current,
                self.states.order(),
                fingerprint,
                &mut self.parent,
            )?;
        }
        if self.dfid_statuses.is_some() {
            let mut take_action = |position: u32, action: &Step| -> Outcome<()> {
                self.action = position;
                machine.next.fill(UNASSIGNED);
                machine.reset_assigned();
                let mut next = Vec::new();
                let walked = machine.reversible(|machine| {
                    action(machine, &mut |machine: &mut Machine<'_>| {
                        next.push(machine.next().to_vec());
                        Ok(())
                    })
                });
                walked.map_err(|bail| self.note_next_error(bail))?;
                self.dfid_batch_size = next.len();
                self.generated += next.len() as u64;
                for state in next {
                    machine.set_next(&state);
                    if state.contains(&UNASSIGNED) {
                        self.successor = state;
                        return Err(Bail(INCOMPLETE_SUCCESSOR));
                    }
                    self.generated -= 1;
                    self.visit_successor(machine, context)?;
                }
                Ok(())
            };
            if let Some(actions) = actions {
                for (position, action) in actions.iter().enumerate() {
                    take_action(position as u32, action)?;
                }
            } else {
                take_action(0, context.next.as_ref().expect("a next-state relation"))?;
            }
        } else if self.probes_block_first {
            let next = context.next.as_ref().expect("a next-state relation");
            let mut successors = machine
                .reversible(|machine| {
                    let mut states = Vec::new();
                    next(machine, &mut |machine: &mut Machine<'_>| {
                        states.push((machine.next().to_vec(), 0));
                        Ok(())
                    })?;
                    Ok(states)
                })
                .map_err(|bail| self.note_next_error(bail))?;
            for (state, fingerprint) in &mut successors {
                if state.contains(&UNASSIGNED) {
                    return Err(Bail(INCOMPLETE_SUCCESSOR));
                }
                machine.set_next(state);
                let epoch = machine.next_epoch();
                self.swap_successor(machine, epoch, self.next_level_id);
                let key = self.compute_key(machine, context, false);
                self.swap_successor(machine, self.expansion_epoch, self.level_id);
                *fingerprint = key?;
            }
            let cache = self
                .states
                .worker_cache()
                .expect("a scalar distributed block");
            for &(_, fingerprint) in &successors {
                cache.observe(fingerprint);
            }
            for (state, fingerprint) in successors {
                machine.set_next(&state);
                self.check_successor(machine, context, Some(fingerprint))?;
            }
        } else {
            match actions {
                None => {
                    let next = context.next.as_ref().expect("a next-state relation");
                    let walked = machine.reversible(|machine| {
                        next(machine, &mut |machine: &mut Machine<'_>| {
                            self.visit_successor(machine, context)
                        })
                    });
                    self.check_pending(machine, context)?;
                    walked.map_err(|bail| self.note_next_error(bail))?;
                }
                Some(actions) => {
                    if is_live_checked {
                        let mut checked = Vec::new();
                        let next = context.next.as_ref().expect("a next-state relation");
                        next(machine, &mut |machine: &mut Machine<'_>| {
                            checked.push(machine.next().to_vec());
                            Ok(())
                        })?;
                        self.checked = Some(checked);
                    }
                    for (position, action) in actions.iter().enumerate() {
                        self.action = position as u32;
                        let walked = machine.reversible(|machine| {
                            action(machine, &mut |machine: &mut Machine<'_>| {
                                self.visit_successor(machine, context)
                            })
                        });
                        self.check_pending(machine, context)?;
                        walked.map_err(|bail| self.note_next_error(bail))?;
                    }
                    if let Some(checked) = self.checked.take()
                        && checked.len() as u64 != self.successors
                    {
                        return Err(Bail(OTHER_STEPS));
                    }
                }
            }
        }
        if let Some(debugger) = machine.debugger() {
            debugger.generated(&machine.live(), Some(&self.current), &self.debug_generated);
            if debugger.is_terminated() {
                return Ok(());
            }
        }
        drop(generation);
        if self.successors == 0 && check_deadlock {
            let count = self.states.count() as u64;
            self.violation = Some(Found {
                kind: ViolationKind::Deadlock { atom: None },
                parent: Some(self.expanding),
                last: None,
                fingerprint: None,
                random: None,
                replayed: None,
                counts: StopCounts {
                    generated: self.generated,
                    distinct: count,
                    queued: count - self.expanding as u64 - 1,
                    depth: self.depth.max(1),
                    ..StopCounts::default()
                },
            });
            return Err(Bail("deadlock"));
        }
        if let (Some(statuses), Some(fingerprint)) = (&mut self.dfid_statuses, fingerprint)
            && (self.dfid_all_done || (self.dfid_leaf && self.dfid_all_nonleaf))
        {
            statuses.done(fingerprint);
        }
        Ok(())
    }
}

impl<T: Reached, E: Entries> Search<'_, T, E> {
    // A failure computing the successors of the state being expanded, which TLC reports with the
    // path to that state, unless the search already found what stopped it.
    // A failure evaluating a constraint or an invariant on an initial state, which TLC reports
    // with the state and the counts so far, the state counted as generated.
    fn note_initial_error(
        &mut self,
        machine: &Machine<'_>,
        site: ErrorSite,
        distinct: u64,
        bail: Bail,
    ) -> Bail {
        if self.violation.is_none() && is_noted_failure(bail.0) {
            self.violation = Some(Found {
                kind: ViolationKind::Error { site },
                parent: None,
                last: Some(machine.current().to_vec()),
                fingerprint: None,
                random: None,
                replayed: None,
                counts: StopCounts {
                    generated: self.generated,
                    distinct,
                    queued: distinct,
                    depth: 1,
                    ..StopCounts::default()
                },
            });
        }
        bail
    }

    fn note_next_error(&mut self, bail: Bail) -> Bail {
        if self.violation.is_none() && is_noted_failure(bail.0) {
            let count = self.states.count() as u64;
            self.violation = Some(Found {
                kind: ViolationKind::Error {
                    site: ErrorSite::Next,
                },
                parent: Some(self.expanding),
                last: None,
                fingerprint: None,
                random: None,
                replayed: None,
                counts: StopCounts {
                    generated: self.generated,
                    distinct: count,
                    queued: count - self.expanding as u64 - 1,
                    depth: self.depth.max(1),
                    ..StopCounts::default()
                },
            });
        }
        bail
    }
}

const CLAIM_SHARE: usize = 4;

fn claim_length(remaining: usize, workers: usize) -> usize {
    ((remaining / workers) / CLAIM_SHARE).max(1)
}

struct Quiet;

impl Reporter for Quiet {
    fn initial_states_started(&mut self) {}
    fn initial_states_progress(&mut self, _count: u64) {}
    fn initial_states(&mut self, _generated: u64, _distinct: u64) {}
    fn progress(&mut self, _generated: u64, _distinct: u64, _queued: u64, _depth: u64) {}
    fn print(&mut self, _store: &Store, _prints: &Prints) {}
}

struct Candidates<'b> {
    before: &'b States,
    budget: usize,
    seen: FingerprintSet,
    ids: Vec<Id>,
    keys: Vec<Id>,
    fingerprints: Vec<u64>,
    parents: Vec<u32>,
    steps: Vec<u32>,
    steps_overflow: bool,
    deferred: Vec<(u32, u64)>,
    collisions: u64,
    claims: Option<&'b Claims>,
    cache: Option<&'b mut remote::Cache>,
    claimed: Vec<u64>,
    contest_edges: Option<Vec<(usize, u64)>>,
}

const CONTEST_EDGE_LIMIT: usize = 4096;

struct Claims {
    slots: Vec<AtomicU64>,
    shift: u32,
    capacity: usize,
}

impl Claims {
    const PROBES: usize = 16;

    fn new(level: usize) -> Self {
        let capacity = Self::capacity_for(level);
        Self {
            slots: (0..capacity).map(|_| AtomicU64::new(0)).collect(),
            shift: u64::BITS - capacity.trailing_zeros(),
            capacity,
        }
    }

    fn capacity_for(level: usize) -> usize {
        (level * 4).next_power_of_two().max(1 << 12)
    }

    /// Claims for a level, in the slots of these where they hold enough, cleared.
    fn reuse(spare: Option<Claims>, level: usize) -> Self {
        let capacity = Self::capacity_for(level);
        match spare {
            Some(mut claims) if (capacity..=capacity * 8).contains(&claims.slots.len()) => {
                for slot in &mut claims.slots[..claims.capacity] {
                    *slot.get_mut() = 0;
                }
                claims.shift = u64::BITS - capacity.trailing_zeros();
                claims.capacity = capacity;
                claims
            }
            _ => Self::new(level),
        }
    }

    #[inline(always)]
    fn touch(&self, fingerprint: u64) {
        table::prefetch(&self.slots[home_slot(fingerprint, self.shift)]);
    }

    fn claim(&self, fingerprint: u64) -> bool {
        if fingerprint == 0 {
            return true;
        }
        let mask = self.capacity - 1;
        let mut slot = home_slot(fingerprint, self.shift);
        for _ in 0..Self::PROBES {
            match self.slots[slot].compare_exchange(
                0,
                fingerprint,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => return true,
                Err(claimed) if claimed == fingerprint => return false,
                Err(_) => slot = (slot + 1) & mask,
            }
        }
        true
    }
}

impl<'b> Candidates<'b> {
    fn new(before: &'b States, claims: Option<&'b Claims>, budget: usize) -> Self {
        Self::reuse(before, claims, budget, &mut Spare::default())
    }

    /// Candidates in what a thread kept of the level before, cleared.
    fn reuse(
        before: &'b States,
        claims: Option<&'b Claims>,
        budget: usize,
        spare: &mut Spare,
    ) -> Self {
        let is_indexed = before.set.indexed();
        let seen = match spare.seen.take() {
            Some(mut seen) if seen.is_indexed() == is_indexed => {
                seen.clear();
                seen
            }
            _ => {
                let capacity =
                    (2 * budget.min(FingerprintSet::INITIAL_CAPACITY / 2)).next_power_of_two();
                FingerprintSet::with_capacity(is_indexed, None, capacity)
            }
        };
        Self {
            before,
            budget,
            seen,
            ids: cleared(&mut spare.ids),
            keys: cleared(&mut spare.keys),
            fingerprints: cleared(&mut spare.fingerprints),
            parents: cleared(&mut spare.parents),
            steps: cleared(&mut spare.steps),
            steps_overflow: false,
            deferred: cleared(&mut spare.deferred),
            collisions: 0,
            claims,
            cache: None,
            claimed: Vec::new(),
            contest_edges: None,
        }
    }

    fn key_of(&self, index: usize) -> &[Id] {
        match self.before.key_width {
            Some(width) => &self.keys[index * width..(index + 1) * width],
            None => &self.ids[index * self.before.width..(index + 1) * self.before.width],
        }
    }
}

impl Reached for Candidates<'_> {
    fn worker_cache(&mut self) -> Option<&mut remote::Cache> {
        self.cache.as_deref_mut()
    }

    fn key_width(&self) -> Option<usize> {
        self.before.key_width
    }

    fn order(&self) -> &[usize] {
        &self.before.order
    }

    fn count(&self) -> usize {
        self.before.count() + self.parents.len()
    }

    #[inline(always)]
    fn touch(&self, fingerprint: u64) {
        self.before.set.touch(fingerprint);
        self.seen.touch(fingerprint);
        if let Some(claims) = self.claims {
            claims.touch(fingerprint);
        }
    }

    fn find(&mut self, key: &[Id], fingerprint: u64) -> Outcome<Result<u32, Slot>> {
        let before = self.before;
        if let Ok(index) = before.set.find(fingerprint)? {
            if before.is_verified && *before.key_of(index as usize) != *key {
                self.collisions += 1;
            }
            return Ok(Ok(index));
        }
        let found = self.seen.find(fingerprint);
        if before.is_verified
            && let Ok(slot) = found
            && self.key_of(self.seen.index(slot) as usize) != key
        {
            self.collisions += 1;
        }
        Ok(found.map(|slot| self.before.count() as u32 + self.seen.known_index(slot)))
    }

    fn probe_successor(
        &mut self,
        key: &[Id],
        fingerprint: u64,
        parent: usize,
    ) -> Outcome<Result<u32, Slot>> {
        if let Some(edges) = &mut self.contest_edges {
            if edges.len() < CONTEST_EDGE_LIMIT {
                edges.push((parent, fingerprint));
            } else {
                self.contest_edges = None;
            }
        }
        self.find(key, fingerprint)
    }

    fn add(
        &mut self,
        state: &[Id],
        key: &[Id],
        fingerprint: u64,
        slot: Slot,
        parent: i32,
        step: u64,
    ) -> Outcome<()> {
        if self.parents.len() >= self.budget {
            return Err(Bail("worker candidate budget reached"));
        }
        let index = self.parents.len() as u32;
        self.ids.extend_from_slice(state);
        if self.before.stores_keys {
            self.keys.extend_from_slice(key);
        }
        self.fingerprints.push(fingerprint);
        self.parents.push(parent as u32);
        if self.before.releases_ids {
            match u32::try_from(step) {
                Ok(step) => self.steps.push(step),
                Err(_) => {
                    self.steps_overflow = true;
                    self.steps.push(0);
                }
            }
        }
        self.seen.insert(slot, fingerprint, index);
        Ok(())
    }

    fn path(&self, _index: usize) -> Vec<Vec<Id>> {
        unreachable!("a search that goes on past violations runs on one thread")
    }

    // Where the key isn't the state, a thread that takes a state for new may have missed another
    // with the same key that another thread found first, whose invariant TLC checks instead.
    fn defers_violation(&mut self, parent: usize, fingerprint: u64) -> bool {
        if self.before.key_width.is_none() {
            return false;
        }
        self.deferred.push((parent as u32, fingerprint));
        true
    }

    fn claims(&mut self, fingerprint: u64) -> bool {
        let Some(claims) = self.claims else {
            return true;
        };
        let is_first = claims.claim(fingerprint);
        if is_first {
            self.claimed.push(fingerprint);
        }
        is_first
    }
}

#[repr(align(128))]
struct Worker<'p> {
    machine: Machine<'p>,
    fingerprints: Fingerprints<Overlaid>,
    canonicalizer: Option<Canonicalizer>,
    bound: Id,
    imported: Vec<Id>,
    spare: Spare,
}

fn cleared<T>(items: &mut Vec<T>) -> Vec<T> {
    let mut items = std::mem::take(items);
    items.clear();
    items
}

/// What a thread found in a level, kept for the next level to clear and fill again.
#[derive(Default)]
struct Spare {
    seen: Option<FingerprintSet>,
    ids: Vec<Id>,
    keys: Vec<Id>,
    fingerprints: Vec<u64>,
    parents: Vec<u32>,
    steps: Vec<u32>,
    deferred: Vec<(u32, u64)>,
    claimed: Vec<Claimed>,
    successors: Vec<u64>,
}

impl Spare {
    fn keep(&mut self, found: Expanded) {
        self.ids = found.ids;
        self.keys = found.keys;
        self.fingerprints = found.fingerprints;
        self.parents = found.parents;
        self.steps = found.steps;
        self.deferred = found.deferred;
        self.claimed = found.claimed;
        self.successors = found.successors;
    }
}

impl Worker<'_> {
    fn attach(
        &mut self,
        store: &Arc<Store>,
        fingerprints: &SharedFingerprints,
        (onces, deep_onces): (&[Id], &[(Id, u32)]),
    ) {
        self.machine.forget_from(self.bound);
        self.machine.adopt_onces(onces, deep_onces);
        self.fingerprints
            .attach(fingerprints, store.value_count() as Id);
        let next_bound = store.value_count() as Id;
        if let Some(canonicalizer) = &mut self.canonicalizer {
            canonicalizer.forget_from(self.bound);
            canonicalizer.set_bound(next_bound);
        }
        self.machine.store.attach(store.clone());
        self.machine.output.clear();
        self.bound = next_bound;
        self.imported.clear();
    }
}

/// Takes what the threads' machines computed that the search's machine keeps: the shapes of the
/// values they assigned, and the constants they computed first.
#[inline(never)]
fn adopt_effects(machine: &mut Machine<'_>, workers: &mut [Worker<'_>]) {
    if let Some(joins) = &mut machine.assigned_shapes {
        for worker in workers.iter_mut() {
            let overlay = &worker.machine.store;
            for (join, found) in joins
                .iter_mut()
                .zip(worker.machine.assigned_shapes.iter_mut().flatten())
            {
                for &id in found.widening() {
                    let id = machine.store.import(overlay, id, &mut worker.imported);
                    machine.store.join_shape(join, id);
                }
                *found = ShapeJoin::default();
            }
        }
    }
    for worker in workers.iter_mut() {
        let overlay = &worker.machine.store;
        for (own, &computed) in machine.onces.iter_mut().zip(&worker.machine.onces) {
            if *own == EMPTY && computed != EMPTY && computed != crate::machine::RETRIED_ONCE {
                *own = machine
                    .store
                    .import(overlay, computed, &mut worker.imported);
            }
        }
        for (own, &(computed, height)) in machine
            .deep_onces
            .iter_mut()
            .zip(&worker.machine.deep_onces)
        {
            if own.0 == EMPTY && computed != EMPTY {
                *own = (
                    machine
                        .store
                        .import(overlay, computed, &mut worker.imported),
                    height,
                );
            }
        }
    }
}

struct Claimed {
    part: usize,
    start: usize,
    end: usize,
    successors: usize,
    candidates: usize,
}

struct Expanded {
    claimed: Vec<Claimed>,
    successors: Vec<u64>,
    graph: Option<Graph>,
    ids: Vec<Id>,
    keys: Vec<Id>,
    fingerprints: Vec<u64>,
    parents: Vec<u32>,
    steps: Vec<u32>,
    steps_overflow: bool,
    deferred: Vec<(u32, u64)>,
    suspects: Vec<u64>,
    contest_edges: Option<Vec<(usize, u64)>>,
    collisions: u64,
    is_past_walk: bool,
    is_membership_unsafe: bool,
    is_class_marked: bool,
}

struct FilledRun {
    thread: usize,
    candidates: usize,
    count: usize,
    start: usize,
    end: usize,
    successors: usize,
}

struct Filled<'f> {
    runs: &'f [FilledRun],
    statuses: &'f [u8],
    stop: usize,
}

struct Share {
    runs: std::ops::Range<usize>,
    statuses: std::ops::Range<usize>,
    new: usize,
    new_before: usize,
    parents: usize,
    steps: usize,
}

struct Places<'s> {
    ids: RowWriter<'s, Id>,
    keys: Option<RowWriter<'s, Id>>,
    parents: RowWriter<'s, i32>,
    steps: Option<RowWriter<'s, u32>>,
    fingerprints: Option<RowWriter<'s, u64>>,
    counts: &'s mut [u32],
}

const SHARE_CANDIDATES: usize = 4096;

const IMPORT_PREFETCH: usize = 8;

fn copy_new(
    expanded: &[Expanded],
    runs: &[FilledRun],
    statuses: &[u8],
    bounds: &[Id],
    (width, key_width): (usize, Option<usize>),
    first_parent: usize,
    mut places: Places<'_>,
) -> Vec<(usize, usize)> {
    let mut own = Vec::new();
    let mut place = 0;
    let mut statuses = statuses.iter();
    for run in runs {
        let found = &expanded[run.thread];
        let bound = bounds[run.thread];
        for index in run.candidates..run.candidates + run.count {
            if statuses.next() != Some(&FILL_NEW) {
                continue;
            }
            let state = &found.ids[index * width..][..width];
            places.ids.write_row(state);
            let mut is_own = state.iter().any(|&id| id >= bound);
            if let (Some(key_width), Some(keys_out)) = (key_width, &mut places.keys) {
                let key = &found.keys[index * key_width..][..key_width];
                keys_out.write_row(key);
                is_own |= key.iter().any(|&id| id >= bound);
            }
            let parent = found.parents[index];
            places.parents.write_one(parent as i32);
            if let Some(steps_out) = &mut places.steps {
                steps_out.write_one(found.steps[index]);
            }
            if let Some(fingerprints_out) = &mut places.fingerprints {
                fingerprints_out.write_one(found.fingerprints[index]);
            }
            places.counts[parent as usize - first_parent] += 1;
            if is_own {
                own.push((place, run.thread));
            }
            place += 1;
        }
    }
    own
}

struct Level {
    partitions: Vec<Step>,
    completed_parts: Vec<AtomicUsize>,
    candidate_budget: usize,
    start: usize,
    end: usize,
    threads: usize,
    number: u64,
    cursor: Padded<AtomicUsize>,
    stop: Padded<AtomicUsize>,
    is_pipelined: bool,
    is_live_checked: bool,
    check_deadlock: bool,
    is_graph_bounded: bool,
    stop_at: Option<usize>,
    test_progress_at: Option<usize>,
    progress_interval: Duration,
    // Whether a tuple pattern reads the class marks of values, which a thread sees only of the
    // values the level began with and of those it built.
    is_class_read: bool,
}

impl Level {
    fn claim(&self) -> Option<(std::ops::Range<usize>, usize)> {
        if !self.partitions.is_empty() {
            let job = self.cursor.fetch_add(1, Ordering::Relaxed) - self.start;
            let parent = self.start + job / self.partitions.len();
            return (parent < self.stop.load(Ordering::Relaxed))
                .then(|| (parent..parent + 1, job % self.partitions.len()));
        }
        let mut start = self.cursor.load(Ordering::Relaxed);
        loop {
            if start >= self.end || start >= self.stop.load(Ordering::Relaxed) {
                return None;
            }
            let length = claim_length(self.end - start, self.threads);
            let claimed = self.cursor.compare_exchange_weak(
                start,
                start + length,
                Ordering::Relaxed,
                Ordering::Relaxed,
            );
            match claimed {
                Ok(_) => return Some((start..start + length, 0)),
                Err(next) => start = next,
            }
        }
    }
}

enum Expansion<'p> {
    Threads(&'p Pool),
    Remote(&'p crate::distributed::Coordinator, usize),
}

#[derive(Default)]
struct ThreadCounts {
    generated: AtomicU64,
    found: AtomicUsize,
    expanded: AtomicUsize,
}

#[derive(Default)]
struct Signal {
    state: Mutex<Signaled>,
    wake: Condvar,
    remaining: AtomicUsize,
}

#[derive(Default)]
struct Signaled {
    is_test_claimed: bool,
    is_test_reported: bool,
}

impl Signal {
    fn lock(&self) -> std::sync::MutexGuard<'_, Signaled> {
        self.state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    fn hold_for_report(&self) {
        let mut state = self.lock();
        state.is_test_claimed = true;
        self.wake.notify_all();
        while !state.is_test_reported {
            state = self
                .wake
                .wait(state)
                .unwrap_or_else(std::sync::PoisonError::into_inner);
        }
    }
}

struct Finishing<'s>(&'s Signal);

impl Drop for Finishing<'_> {
    fn drop(&mut self) {
        if self.0.remaining.fetch_sub(1, Ordering::Relaxed) == 1 {
            let _guard = self.0.lock();
            self.0.wake.notify_one();
        }
    }
}

#[repr(align(128))]
struct Padded<T>(T);

impl<T> std::ops::Deref for Padded<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

struct Shared<'s> {
    context: &'s EngineContext,
    before: &'s States,
    level: &'s Level,
    actions: Option<&'s [Step]>,
    is_recording: bool,
    reports_progress: bool,
    warned: &'s HashMap<crate::RuntimeWarning, u32>,
    claims: Option<&'s Claims>,
    tracks_contests: bool,
}

fn expand_claimed(
    worker: &mut Worker<'_>,
    shared: &Shared<'_>,
    counts: &ThreadCounts,
    signal: &Signal,
) -> Expanded {
    let (before, level) = (shared.before, shared.level);
    let mut candidates = Candidates::reuse(
        before,
        shared.claims,
        level.candidate_budget,
        &mut worker.spare,
    );
    candidates.contest_edges = shared.tracks_contests.then(Vec::new);
    let mut quiet = Quiet;
    let mut search = Search::new(
        candidates,
        &mut quiet,
        false,
        level.is_pipelined,
        worker.machine.program.polynomial(),
    );
    search.level = level.number;
    search.graph = shared.is_recording.then(|| {
        Graph::for_search(
            shared.context,
            shared.actions.is_some(),
            before.key_width.is_some(),
        )
    });
    std::mem::swap(&mut search.fingerprints, &mut worker.fingerprints);
    search.canonicalizer = worker.canonicalizer.take();
    let (mut claimed, mut successors) = (
        cleared(&mut worker.spare.claimed),
        cleared(&mut worker.spare.successors),
    );
    let mut suspects = Vec::new();
    let width = before.width;
    let mut generated = 0;
    let mut completed = 0;
    'claiming: while let Some((run, part)) = level.claim() {
        if level.test_progress_at.is_some_and(|at| run.contains(&at)) {
            signal.hold_for_report();
        }
        claimed.push(Claimed {
            part,
            start: run.start,
            end: run.end,
            successors: successors.len(),
            candidates: search.states.parents.len(),
        });
        let rows = before.ids.range(run.clone());
        let fingerprints = before
            .stores_fingerprints
            .then(|| before.fingerprints.range(run.clone()));
        for (offset, expanding) in run.enumerate() {
            if expanding >= level.stop.load(Ordering::Relaxed) {
                break 'claiming;
            }
            search.expanding = expanding;
            search.states.claimed.clear();
            search.current.clear();
            search
                .current
                .extend_from_slice(&rows[offset * width..(offset + 1) * width]);
            let fingerprint = fingerprints.as_ref().map(|fps| fps[offset]);
            let machine = &mut worker.machine;
            let context = shared.context;
            match search.expand(
                machine,
                context,
                fingerprint,
                level
                    .partitions
                    .get(part)
                    .map(std::slice::from_ref)
                    .or(shared.actions),
                level.is_live_checked,
                level.check_deadlock && level.partitions.is_empty(),
            ) {
                // A warning TLC may print, raised in the walk of this state or in its
                // successors' checks, must come out in its place among what the search prints,
                // which the thread can't give it: the level stops here, and its rest runs on one
                // thread, which expands this state again and prints it. A warning TLC never
                // prints again goes unreported, as it would on one thread.
                Ok(())
                    if machine.output.iter().any(|printed| {
                        matches!(printed, Printed::Warning(warning) if {
                            shared.warned.get(warning).is_none_or(|&count| count < 2)
                        })
                    }) =>
                {
                    machine.output.clear();
                    level.stop.fetch_min(expanding, Ordering::Relaxed);
                    suspects = std::mem::take(&mut search.states.claimed);
                    break 'claiming;
                }
                Ok(()) => {
                    machine.output.clear();
                    successors.push(search.successors);
                    if let Some(graph) = &mut search.graph {
                        graph.edge_offsets.push(graph.edges.len() as u32);
                    }
                    if !shared.reports_progress {
                        continue;
                    }
                    generated += search.successors;
                    counts.generated.store(generated, Ordering::Relaxed);
                    counts
                        .found
                        .store(search.states.parents.len(), Ordering::Relaxed);
                    if level.partitions.is_empty()
                        || level.completed_parts[expanding - level.start]
                            .fetch_add(1, Ordering::Relaxed)
                            + 1
                            == level.partitions.len()
                    {
                        completed += 1;
                    }
                    counts.expanded.store(completed, Ordering::Relaxed);
                }
                Err(_) => {
                    machine.output.clear();
                    level.stop.fetch_min(expanding, Ordering::Relaxed);
                    suspects = std::mem::take(&mut search.states.claimed);
                    break 'claiming;
                }
            }
        }
    }
    std::mem::swap(&mut worker.fingerprints, &mut search.fingerprints);
    worker.canonicalizer = search.canonicalizer.take();
    let found = search.states;
    worker.spare.seen = Some(found.seen);
    Expanded {
        claimed,
        successors,
        graph: search.graph,
        ids: found.ids,
        keys: found.keys,
        fingerprints: found.fingerprints,
        parents: found.parents,
        steps: found.steps,
        steps_overflow: found.steps_overflow,
        deferred: found.deferred,
        suspects,
        contest_edges: found.contest_edges,
        collisions: found.collisions,
        is_past_walk: worker.machine.is_past_walk,
        is_membership_unsafe: worker.machine.is_membership_unsafe,
        is_class_marked: level.is_class_read && worker.machine.store.has_new_marks(),
    }
}

impl Search<'_, States> {
    #[allow(clippy::too_many_arguments)]
    fn expand_level(
        &mut self,
        machine: &mut Machine<'_>,
        workers: &mut [Worker<'_>],
        expansion: Expansion<'_>,
        context: &EngineContext,
        level: &Level,
        actions: Option<&[Step]>,
        out_degrees: &mut [u64; OUT_DEGREE_BUCKETS],
        progress_at: Option<&mut Instant>,
    ) -> Outcome<()> {
        let pool = match expansion {
            Expansion::Threads(pool) => pool,
            Expansion::Remote(coordinator, peers) => {
                return self.expand_remote_level(
                    machine,
                    level,
                    (coordinator, peers),
                    actions.map_or(0, <[Step]>::len),
                    out_degrees,
                    progress_at,
                );
            }
        };
        let workers = &mut workers[..level.threads];
        let claims = (level.partitions.is_empty()
            && !level.is_live_checked
            && self.states.key_width.is_none()
            && !self.states.is_verified
            && !context.invariants.is_empty())
        .then(|| Claims::reuse(self.spare_claims.take(), level.end - level.start));
        let reports_progress =
            !level.is_class_read && (progress_at.is_some() || level.test_progress_at.is_some());
        let shared = Shared {
            reports_progress,
            context,
            before: &self.states,
            level,
            actions,
            is_recording: self.graph.is_some(),
            warned: &self.warned,
            claims: claims.as_ref(),
            tracks_contests: self.is_contest_tracked
                && self.contested.is_some()
                && self.level_first + 1 < level.end,
        };
        let tracks_contests = shared.tracks_contests;
        let store = Arc::new(std::mem::replace(&mut machine.store, Store::placeholder()));
        let fingerprints = self.fingerprints.share();
        let onces = (&machine.onces[..], &machine.deep_onces[..]);
        let counts: Vec<Padded<ThreadCounts>> = workers
            .iter()
            .map(|_| Padded(ThreadCounts::default()))
            .collect();
        let signal = Signal {
            remaining: AtomicUsize::new(workers.len()),
            ..Signal::default()
        };
        let reporter = &mut *self.reporter;
        let (generated, depth) = (self.generated, self.depth);
        let stored = self.states.count();
        let report = |reporter: &mut dyn Reporter| {
            let found = counts
                .iter()
                .map(|counts| counts.found.load(Ordering::Relaxed))
                .max()
                .unwrap_or(0);
            let distinct = (stored + found) as u64;
            let expanded: usize = counts
                .iter()
                .map(|counts| counts.expanded.load(Ordering::Relaxed))
                .sum();
            reporter.progress(
                generated
                    + counts
                        .iter()
                        .map(|counts| counts.generated.load(Ordering::Relaxed))
                        .sum::<u64>(),
                distinct,
                distinct - (level.start + expanded) as u64,
                if found > 0 {
                    depth.max(level.number + 1)
                } else {
                    depth
                }
                .max(1),
            );
        };
        let journal = tla_values::written::current();
        let expanded: Vec<Expanded> = pool.scope(|scope| {
            let round = scope.post(workers.iter_mut().zip(&counts).map(|(worker, counts)| {
                let (shared, store, fingerprints, signal, journal) =
                    (&shared, &store, &fingerprints, &signal, &journal);
                move || {
                    let _entered = journal.as_ref().map(tla_values::written::Journal::enter);
                    let _finishing = reports_progress.then(|| Finishing(signal));
                    worker.attach(store, fingerprints, onces);
                    expand_claimed(worker, shared, counts, signal)
                }
            }));
            // TLC reports its progress on a timer while its workers run, whatever their depth
            // (AbstractChecker.runTLC, ModelChecker.runTLCContinueDoing). The timer only wakes
            // this thread to report.
            if !reports_progress {
                return round.join();
            }
            let mut progress_at = progress_at;
            let mut state = signal.lock();
            while signal.remaining.load(Ordering::Relaxed) > 0 {
                if state.is_test_claimed && !state.is_test_reported {
                    report(reporter);
                    state.is_test_reported = true;
                    signal.wake.notify_all();
                    continue;
                }
                let now = Instant::now();
                state = match progress_at.as_deref_mut() {
                    Some(at) if now >= *at => {
                        *at = now + level.progress_interval;
                        report(reporter);
                        state
                    }
                    Some(at) => {
                        signal
                            .wake
                            .wait_timeout(state, *at - now)
                            .unwrap_or_else(std::sync::PoisonError::into_inner)
                            .0
                    }
                    None => signal
                        .wake
                        .wait(state)
                        .unwrap_or_else(std::sync::PoisonError::into_inner),
                };
            }
            drop(state);
            round.join()
        });
        for worker in workers.iter_mut() {
            worker.machine.store.detach();
            worker.fingerprints.detach();
        }
        machine.store = Arc::into_inner(store).expect("the store, once the threads let go of it");
        self.fingerprints.take_back(fingerprints);
        if expanded.iter().any(|found| found.is_class_marked) {
            for (worker, found) in workers.iter_mut().zip(expanded) {
                for join in worker.machine.assigned_shapes.iter_mut().flatten() {
                    *join = ShapeJoin::default();
                }
                worker.spare.keep(found);
            }
            if claims.is_some() {
                self.spare_claims = claims;
            }
            self.is_class_raced = true;
            return Ok(());
        }
        for worker in workers.iter() {
            machine.store.take_marks(&worker.machine.store);
        }
        let mut stop = level.stop.load(Ordering::Relaxed);
        let suspects: HashSet<u64> = expanded
            .iter()
            .flat_map(|found| &found.suspects)
            .copied()
            .collect();
        if !suspects.is_empty() {
            for found in &expanded {
                for (fingerprint, &parent) in found.fingerprints.iter().zip(&found.parents) {
                    if (parent as usize) < stop && suspects.contains(fingerprint) {
                        stop = parent as usize;
                    }
                }
            }
        }
        let mut owners: Vec<(usize, usize)> = expanded
            .iter()
            .enumerate()
            .flat_map(|(thread, found)| (0..found.claimed.len()).map(move |run| (thread, run)))
            .collect();
        owners.sort_unstable_by_key(|&(thread, run)| {
            let run = &expanded[thread].claimed[run];
            (run.start, run.part)
        });
        let mut partition_successors = Vec::new();
        if !level.partitions.is_empty() {
            // Only a complete parent may enter the BFS queue. Replay an uncertain parent
            // from its first action, including when separate empty partitions together deadlock.
            if let Some(parent) = expanded
                .iter()
                .flat_map(|found| &found.deferred)
                .map(|&(parent, _)| parent as usize)
                .min()
            {
                stop = stop.min(parent);
            }
            partition_successors.resize(stop - level.start, 0u64);
            for &(thread, run) in &owners {
                let found = &expanded[thread];
                let run = &found.claimed[run];
                if run.start >= stop {
                    break;
                }
                partition_successors[run.start - level.start] += found.successors[run.successors];
            }
            if level.check_deadlock
                && let Some(deadlock) = partition_successors.iter().position(|&n| n == 0)
            {
                stop = level.start + deadlock;
            }
        }
        let width = self.states.width;
        let stored_key_width = self.states.stored_key_width();
        let is_verified = self.states.is_verified;
        if expanded.iter().any(|found| found.steps_overflow) {
            self.states.releases_ids = false;
        }
        let before_count = self.states.count();
        let candidates: usize = expanded.iter().map(|found| found.parents.len()).sum();
        let states = before_count.saturating_add(candidates);
        let is_within_bounds = match &self.graph {
            None => states <= u32::MAX as usize,
            Some(graph) => {
                let steps: usize = expanded
                    .iter()
                    .filter_map(|found| found.graph.as_ref())
                    .map(|steps| steps.edges.len())
                    .sum();
                (!level.is_graph_bounded || states <= MAXIMUM_GRAPH_STATES)
                    && states < i32::MAX as usize
                    && graph.edges.len() + steps < i32::MAX as usize
            }
        };
        let filled = (level.partitions.is_empty()
            && !is_verified
            && is_within_bounds
            && expanded.iter().all(|found| found.deferred.is_empty()))
        .then(|| {
            let runs: Vec<FilledRun> = owners
                .iter()
                .map_while(|&(thread, run)| {
                    let found = &expanded[thread];
                    let claimed = &found.claimed[run];
                    let end = found
                        .claimed
                        .get(run + 1)
                        .map_or(found.parents.len(), |next| next.candidates);
                    let parents = &found.parents[claimed.candidates..end];
                    (claimed.start < stop).then(|| FilledRun {
                        thread,
                        candidates: claimed.candidates,
                        count: if claimed.end <= stop {
                            parents.len()
                        } else {
                            parents.partition_point(|&parent| (parent as usize) < stop)
                        },
                        start: claimed.start,
                        end: claimed.end,
                        successors: claimed.successors,
                    })
                })
                .collect();
            let fingerprints: Vec<&[u64]> = runs
                .iter()
                .map(|run| &expanded[run.thread].fingerprints[run.candidates..][..run.count])
                .collect();
            let (statuses, indices) = self.states.set.fill(
                &fingerprints,
                pool,
                before_count as u32,
                self.graph.is_some(),
            )?;
            Ok::<_, Bail>((runs, statuses, indices))
        })
        .transpose()?;
        let mut new_counts = vec![0u32; level.end - level.start];
        let fits = self.states.ids.fits(states)
            && self.states.keys.fits(states)
            && self.states.parents.fits(states)
            && self.states.steps.fits(states)
            && self.states.fingerprints.fits(states);
        let (statuses, merged) = match filled {
            Some((runs, statuses, indices))
                if fits
                    && self
                        .graph
                        .as_ref()
                        .is_none_or(|graph| graph.reals.is_none()) =>
            {
                if self.states.releases_ids {
                    self.states.ids.release_before(stop);
                }
                if self.states.releases_fingerprints {
                    self.states.fingerprints.release_before(stop);
                }
                self.add_filled(
                    machine,
                    workers,
                    &expanded,
                    &Filled {
                        runs: &runs,
                        statuses: &statuses,
                        stop,
                    },
                    &indices,
                    level.number,
                    pool,
                    &mut new_counts,
                );
                (None, true)
            }
            Some((_, statuses, indices)) => (Some((statuses, indices)), false),
            None => (None, false),
        };
        let mut position = 0;
        let (mut state, mut key) = (Vec::with_capacity(width), Vec::with_capacity(width));
        let mut resolved: Vec<Vec<u32>> = expanded
            .iter()
            .map(|found| match self.graph {
                Some(_) if !merged => vec![u32::MAX; found.parents.len()],
                _ => Vec::new(),
            })
            .collect();
        let unmerged = if merged { &[][..] } else { &owners[..] };
        let mut partition_parent: Option<usize> = None;
        let mut partition_base = 0u64;
        'states: for &(thread, run) in unmerged {
            let found = &expanded[thread];
            let claimed = &found.claimed[run];
            let next = found.claimed.get(run + 1);
            let worker = &mut workers[thread];
            let overlay = &worker.machine.store;
            let mut import = |ids: &[Id], into: &mut Vec<Id>| {
                into.clear();
                into.extend(
                    ids.iter()
                        .map(|&id| machine.store.import(overlay, id, &mut worker.imported)),
                );
            };
            let mut candidate = claimed.candidates;
            let mut deferred = found
                .deferred
                .partition_point(|&(parent, _)| (parent as usize) < claimed.start);
            for (offset, parent) in (claimed.start..claimed.end).enumerate() {
                if parent > stop {
                    break 'states;
                }
                while let Some(&(at, fingerprint)) = found.deferred.get(deferred)
                    && at as usize == parent
                {
                    if self.states.set.find(fingerprint)?.is_err() {
                        stop = parent;
                        break 'states;
                    }
                    deferred += 1;
                }
                if parent == stop {
                    break 'states;
                }
                if self.graph.as_ref().is_some_and(|graph| {
                    level.is_graph_bounded && self.states.count() > MAXIMUM_GRAPH_STATES
                        || self.states.count() >= i32::MAX as usize
                        || graph.edges.len() >= i32::MAX as usize
                }) {
                    stop = parent;
                    break 'states;
                }
                if !level.partitions.is_empty() && partition_parent != Some(parent) {
                    partition_parent = Some(parent);
                    partition_base = 0;
                }
                let parent_generated = found.successors[claimed.successors + offset];
                self.generated += parent_generated;
                let candidates =
                    candidate..next.map_or(found.parents.len(), |next| next.candidates);
                for index in candidates {
                    if found.parents[index] as usize != parent {
                        break;
                    }
                    candidate += 1;
                    let status = statuses
                        .as_ref()
                        .map_or(FILL_LEFT, |(statuses, _)| statuses[position]);
                    if status == FILL_SEEN {
                        if let Some(index) = resolved[thread].get_mut(index) {
                            *index = statuses.as_ref().expect("the fill's indices").1[position];
                        }
                        position += 1;
                        continue;
                    }
                    position += 1;
                    let fingerprint = found.fingerprints[index];
                    let ids = &found.ids[index * width..(index + 1) * width];
                    let keys = stored_key_width
                        .map(|key_width| &found.keys[index * key_width..(index + 1) * key_width]);
                    let slot = if status == FILL_NEW {
                        None
                    } else {
                        if statuses.is_none()
                            && let Some(&ahead) = found.fingerprints.get(index + MERGE_PREFETCH)
                        {
                            self.states.set.touch(ahead);
                        }
                        if is_verified {
                            import(keys.unwrap_or(ids), &mut key);
                        }
                        match self.states.find(&key, fingerprint)? {
                            Ok(found) => {
                                if let Some(index) = resolved[thread].get_mut(index) {
                                    *index = found;
                                }
                                continue;
                            }
                            Err(slot) => Some(slot),
                        }
                    };
                    if self.states.count() >= u32::MAX as usize {
                        return Err(TOO_MANY_STATES);
                    }
                    if let Some(index) = resolved[thread].get_mut(index) {
                        *index = self.states.count() as u32;
                        debug_assert!(
                            statuses
                                .as_ref()
                                .is_none_or(|(_, found)| found[position - 1] == *index),
                            "a fill that gave a new state another index than the merge"
                        );
                    }
                    import(ids, &mut state);
                    if let Some(keys) = keys {
                        import(keys, &mut key);
                    }
                    let step = if self.states.releases_ids {
                        partition_base + u64::from(found.steps[index])
                    } else {
                        0
                    };
                    match slot {
                        Some(slot) => {
                            self.states.add(
                                &state,
                                &key,
                                fingerprint,
                                slot,
                                parent as i32,
                                step,
                            )?;
                        }
                        None => self
                            .states
                            .push(&state, &key, fingerprint, parent as i32, step),
                    }
                    new_counts[parent - level.start] += 1;
                    self.depth = self.depth.max(level.number + 1);
                }
                if !level.partitions.is_empty() {
                    partition_base = partition_base.saturating_add(parent_generated);
                }
                if let Some(graph) = &mut self.graph {
                    let steps_of = found.graph.as_ref().expect("a thread's steps");
                    let at = claimed.successors + offset;
                    let steps =
                        steps_of.edge_offsets[at] as usize..steps_of.edge_offsets[at + 1] as usize;
                    let resolved = &resolved[thread];
                    graph
                        .edges
                        .extend(steps_of.edges[steps.clone()].iter().map(|&target| {
                            let target = target as usize;
                            if target < before_count {
                                target as u32
                            } else {
                                let index = resolved[target - before_count];
                                debug_assert_ne!(
                                    index,
                                    u32::MAX,
                                    "a step to a state not yet taken"
                                );
                                index
                            }
                        }));
                    if let (Some(labels), Some(labels_of)) = (&mut graph.labels, &steps_of.labels) {
                        labels.extend_from_slice(&labels_of[steps.clone()]);
                    }
                    if let (Some(pieces), Some(pieces_of)) = (&mut graph.pieces, &steps_of.pieces) {
                        let width = graph.piece_width;
                        pieces
                            .extend_from_slice(&pieces_of[steps.start * width..steps.end * width]);
                    }
                    if let (Some(reals), Some(reals_of)) = (&mut graph.reals, &steps_of.reals) {
                        import(
                            &reals_of[steps.start * width..steps.end * width],
                            &mut state,
                        );
                        reals.extend_from_slice(&state);
                    }
                    graph.successor_counts.push(found.successors[at] as u32);
                    graph.new_counts.push(new_counts[parent - level.start]);
                    graph.edge_offsets.push(graph.edges.len() as u32);
                    graph.diameters.push(self.depth.max(1) as u32);
                }
            }
        }
        if tracks_contests {
            self.record_shared_contests(&expanded, stop);
        }
        new_counts.truncate(stop - level.start);
        if self.chain_expansions == level.start {
            self.chain_expansions += new_counts
                .iter()
                .zip(partition_successors)
                .take_while(|&(&new, generated)| new == 1 && generated == 1)
                .count();
        }
        for &count in &new_counts {
            out_degrees[(count as usize).min(OUT_DEGREE_BUCKETS - 1)] += 1;
        }
        for found in &expanded {
            self.states.collisions += found.collisions;
            machine.is_past_walk |= found.is_past_walk;
            machine.is_membership_unsafe |= found.is_membership_unsafe;
        }
        adopt_effects(machine, workers);
        if !merged {
            if self.states.releases_ids {
                self.states.ids.release_before(stop);
            }
            if self.states.releases_fingerprints {
                self.states.fingerprints.release_before(stop);
            }
        }
        self.expanding = stop;
        if claims.is_some() {
            self.spare_claims = claims;
        }
        for worker in workers.iter() {
            self.fingerprints
                .absorb(&worker.fingerprints, &worker.imported);
        }
        for (worker, found) in workers.iter_mut().zip(expanded) {
            worker.spare.keep(found);
        }
        if stop < level.end && level.stop_at == Some(stop) {
            return Err(Bail("stopped where TLA_NEXT_STOP_AT asked"));
        }
        Ok(())
    }

    fn record_shared_contests(&mut self, expanded: &[Expanded], stop: usize) {
        let Some(contested) = &mut self.contested else {
            return;
        };
        for worker in expanded {
            let Some(edges) = &worker.contest_edges else {
                self.contested = None;
                return;
            };
            for &(from, fingerprint) in edges.iter().take_while(|&&(from, _)| from < stop) {
                let Ok(Ok(index)) = self.states.set.find(fingerprint) else {
                    self.contested = None;
                    return;
                };
                let index = index as usize;
                if let Some(parent) = self.states.parent(index).and_then(parent_index)
                    && parent != from
                    && parent >= self.level_first
                {
                    contested.insert(index);
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn add_filled(
        &mut self,
        machine: &mut Machine<'_>,
        workers: &mut [Worker<'_>],
        expanded: &[Expanded],
        filled: &Filled<'_>,
        indices: &[u32],
        level_number: u64,
        pool: &Pool,
        new_counts: &mut [u32],
    ) {
        let &Filled {
            runs,
            statuses,
            stop,
        } = filled;
        let (width, stored_key_width) = (self.states.width, self.states.stored_key_width());
        let stores_fingerprints = self.states.stores_fingerprints;
        let stores_steps = self.states.releases_ids;
        let is_graph = self.graph.is_some();
        let parents_of = |run: &FilledRun| run.end.min(stop) - run.start;
        let steps_of = |run: &FilledRun| match &expanded[run.thread].graph {
            Some(steps) if is_graph => {
                let offsets = &steps.edge_offsets[run.successors..];
                (offsets[parents_of(run)] - offsets[0]) as usize
            }
            _ => 0,
        };
        for run in runs {
            let counts = &expanded[run.thread].successors[run.successors..][..parents_of(run)];
            self.generated += counts.iter().copied().sum::<u64>();
        }
        if statuses.is_empty() && !is_graph {
            return;
        }
        let weight = statuses.len() + runs.iter().map(steps_of).sum::<usize>();
        let threads = workers.len().min(weight / SHARE_CANDIDATES).max(1);
        let length = weight.div_ceil(threads);
        let mut shares: Vec<Share> = Vec::with_capacity(threads);
        let (mut first, mut position, mut end, mut new_before) = (0, 0, 0, 0);
        let (mut parents, mut steps) = (0, 0);
        for (index, run) in runs.iter().enumerate() {
            end += run.count;
            parents += parents_of(run);
            steps += steps_of(run);
            if end - position + steps >= length || index + 1 == runs.len() {
                let new = statuses[position..end]
                    .iter()
                    .filter(|&&status| status == FILL_NEW)
                    .count();
                shares.push(Share {
                    runs: first..index + 1,
                    statuses: position..end,
                    new,
                    new_before,
                    parents,
                    steps,
                });
                new_before += new;
                (first, position, parents, steps) = (index + 1, end, 0, 0);
            }
        }
        let before = self.states.count();
        let count = before + new_before;
        if count == before && !is_graph {
            return;
        }
        let depths = (
            self.depth.max(1) as u32,
            self.depth.max(level_number + 1).max(1) as u32,
        );
        if count > before {
            self.depth = self.depth.max(level_number + 1);
        }
        let mut places_of: Vec<Vec<(usize, usize)>> = vec![Vec::new(); expanded.len()];
        if is_graph {
            let mut position = 0;
            for run in runs {
                places_of[run.thread].push((run.candidates, position));
                position += run.count;
            }
        }
        let sources = StepSources {
            expanded,
            places_of: &places_of,
            indices,
            before_count: before,
            depths,
        };
        let added = count - before;
        let states = &mut self.states;
        states.ids.resize_rows(count, 0);
        states.parents.resize_rows(count, 0);
        if stored_key_width.is_some() {
            states.keys.resize_rows(count, 0);
        }
        if stores_steps {
            states.steps.resize_rows(count, 0);
        }
        if stores_fingerprints {
            states.fingerprints.resize_rows(count, 0);
        }
        let mut ids = states.ids.take_row_slices(before, added);
        let mut keys = stored_key_width.map(|_| states.keys.take_row_slices(before, added));
        let mut parents = states.parents.take_row_slices(before, added);
        let mut steps_slices = stores_steps.then(|| states.steps.take_row_slices(before, added));
        let mut fingerprints =
            stores_fingerprints.then(|| states.fingerprints.take_row_slices(before, added));
        let mut counts = new_counts;
        let mut graph = self.graph.as_mut().map(|graph| {
            graph.extend_for(
                shares.iter().map(|share| share.steps).sum(),
                shares.iter().map(|share| share.parents).sum(),
            )
        });
        let bounds: Vec<Id> = workers.iter().map(|worker| worker.bound).collect();
        let (bounds, sources) = (&bounds[..], &sources);
        let is_alone = shares.len() == 1;
        let mut copies = Vec::with_capacity(shares.len());
        for share in &shares {
            let share_runs = &runs[share.runs.clone()];
            let first_parent = share_runs[0].start;
            let places = Places {
                ids: ids.take_front(share.new),
                keys: keys.as_mut().map(|keys| keys.take_front(share.new)),
                parents: parents.take_front(share.new),
                steps: steps_slices
                    .as_mut()
                    .map(|steps| steps.take_front(share.new)),
                fingerprints: fingerprints
                    .as_mut()
                    .map(|fingerprints| fingerprints.take_front(share.new)),
                counts: take_front(&mut counts, share.parents),
            };
            let steps = graph
                .as_mut()
                .map(|graph| graph.take_front(share.steps, share.parents));
            let statuses = &statuses[share.statuses.clone()];
            let new_before = share.new_before;
            copies.push(move || {
                let Places {
                    ids,
                    keys,
                    parents,
                    steps: step_writer,
                    fingerprints,
                    counts,
                } = places;
                let own = copy_new(
                    expanded,
                    share_runs,
                    statuses,
                    bounds,
                    (width, stored_key_width),
                    first_parent,
                    Places {
                        ids,
                        keys,
                        parents,
                        steps: step_writer,
                        fingerprints,
                        counts: &mut *counts,
                    },
                );
                if let Some(steps) = steps {
                    copy_steps(sources, share_runs, stop, counts, new_before, steps);
                }
                own
            });
        }
        let own: Vec<Vec<(usize, usize)>> = if is_alone {
            copies.into_iter().map(|copy| copy()).collect()
        } else {
            pool.run(copies)
        };
        let mut place = before;
        for (share, own) in shares.iter().zip(own) {
            for (position, &(offset, thread)) in own.iter().enumerate() {
                if let Some(&(offset, thread)) = own.get(position + IMPORT_PREFETCH) {
                    let at = place + offset;
                    let overlay = &workers[thread].machine.store;
                    for &id in states.ids.row_slice(at) {
                        machine.store.prefetch_import(overlay, id);
                    }
                    if stored_key_width.is_some() {
                        for &id in states.keys.row_slice(at) {
                            machine.store.prefetch_import(overlay, id);
                        }
                    }
                }
                let worker = &mut workers[thread];
                let at = place + offset;
                for id in states.ids.row_slice_mut(at) {
                    if *id >= worker.bound {
                        *id =
                            machine
                                .store
                                .import(&worker.machine.store, *id, &mut worker.imported);
                    }
                }
                if stored_key_width.is_some() {
                    for id in states.keys.row_slice_mut(at) {
                        if *id >= worker.bound {
                            *id = machine.store.import(
                                &worker.machine.store,
                                *id,
                                &mut worker.imported,
                            );
                        }
                    }
                }
            }
            place += share.new;
        }
    }
}

struct StepSources<'s> {
    expanded: &'s [Expanded],
    places_of: &'s [Vec<(usize, usize)>],
    indices: &'s [u32],
    before_count: usize,
    depths: (u32, u32),
}

struct StepPlaces<'g> {
    edges: &'g mut [u32],
    labels: Option<&'g mut [u32]>,
    pieces: Option<&'g mut [u8]>,
    piece_width: usize,
    first_edge: usize,
    successor_counts: &'g mut [u32],
    new_counts: &'g mut [u32],
    edge_offsets: &'g mut [u32],
    diameters: &'g mut [u32],
}

impl<'g> StepPlaces<'g> {
    fn take_front(&mut self, steps: usize, parents: usize) -> StepPlaces<'g> {
        let first_edge = self.first_edge;
        self.first_edge += steps;
        let width = self.piece_width;
        StepPlaces {
            edges: take_front(&mut self.edges, steps),
            labels: self.labels.as_mut().map(|labels| take_front(labels, steps)),
            pieces: self
                .pieces
                .as_mut()
                .map(|pieces| take_front(pieces, steps * width)),
            piece_width: width,
            first_edge,
            successor_counts: take_front(&mut self.successor_counts, parents),
            new_counts: take_front(&mut self.new_counts, parents),
            edge_offsets: take_front(&mut self.edge_offsets, parents),
            diameters: take_front(&mut self.diameters, parents),
        }
    }
}

impl Graph {
    fn extend_for(&mut self, steps: usize, parents: usize) -> StepPlaces<'_> {
        fn grow<T: Copy + Default>(list: &mut Vec<T>, by: usize) -> &mut [T] {
            let from = list.len();
            list.resize(from + by, T::default());
            &mut list[from..]
        }
        let first_edge = self.edges.len();
        StepPlaces {
            edges: grow(&mut self.edges, steps),
            labels: self.labels.as_mut().map(|labels| grow(labels, steps)),
            pieces: self
                .pieces
                .as_mut()
                .map(|pieces| grow(pieces, steps * self.piece_width)),
            piece_width: self.piece_width,
            first_edge,
            successor_counts: grow(&mut self.successor_counts, parents),
            new_counts: grow(&mut self.new_counts, parents),
            edge_offsets: grow(&mut self.edge_offsets, parents),
            diameters: grow(&mut self.diameters, parents),
        }
    }
}

fn copy_steps(
    sources: &StepSources<'_>,
    runs: &[FilledRun],
    stop: usize,
    mut counts: &[u32],
    new_before: usize,
    mut places: StepPlaces<'_>,
) {
    let mut is_deeper = new_before > 0;
    for run in runs {
        let found = &sources.expanded[run.thread];
        let steps_of = found.graph.as_ref().expect("a thread's steps");
        let places_of = &sources.places_of[run.thread];
        let place_of = |candidate: usize| {
            let (first, place) =
                places_of[places_of.partition_point(|&(first, _)| first <= candidate) - 1];
            place + candidate - first
        };
        let own = run.candidates..run.candidates + run.count;
        let first_place = place_of(run.candidates);
        let parents = run.end.min(stop) - run.start;
        let offsets = &steps_of.edge_offsets[run.successors..=run.successors + parents];
        let steps = offsets[0] as usize..offsets[parents] as usize;
        let length = steps.len();
        let first_edge = places.first_edge;
        let mut run_places = places.take_front(length, parents);
        for (place, &target) in run_places
            .edges
            .iter_mut()
            .zip(&steps_of.edges[steps.clone()])
        {
            let target = target as usize;
            *place = match target.checked_sub(sources.before_count) {
                None => target as u32,
                Some(candidate) if own.contains(&candidate) => {
                    sources.indices[first_place + candidate - run.candidates]
                }
                Some(candidate) => sources.indices[place_of(candidate)],
            };
        }
        if let (Some(labels), Some(labels_of)) = (&mut run_places.labels, &steps_of.labels) {
            labels.copy_from_slice(&labels_of[steps.clone()]);
        }
        if let (Some(pieces), Some(pieces_of)) = (&mut run_places.pieces, &steps_of.pieces) {
            let width = run_places.piece_width;
            pieces.copy_from_slice(&pieces_of[steps.start * width..steps.end * width]);
        }
        for (dst, &count) in run_places
            .successor_counts
            .iter_mut()
            .zip(&found.successors[run.successors..][..parents])
        {
            *dst = count as u32;
        }
        let (run_counts, rest) = counts.split_at(parents);
        counts = rest;
        run_places.new_counts.copy_from_slice(run_counts);
        for (parent, &count) in run_counts.iter().enumerate() {
            run_places.edge_offsets[parent] =
                (first_edge + (offsets[parent + 1] - offsets[0]) as usize) as u32;
            is_deeper |= count > 0;
            run_places.diameters[parent] = if is_deeper {
                sources.depths.1
            } else {
                sources.depths.0
            };
        }
    }
}

fn take_front<'s, T>(slice: &mut &'s mut [T], count: usize) -> &'s mut [T] {
    let (front, rest) = std::mem::take(slice).split_at_mut(count);
    *slice = rest;
    front
}

fn holds_all_changed_none(machine: &mut Machine<'_>, context: &EngineContext) -> Outcome<bool> {
    for constraint in &context.constraints {
        if !crate::context::holds(machine, &constraint.eval)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(crate) fn describe(error: CompileError) -> String {
    match error {
        CompileError::Bail(reason) | CompileError::Decline(reason) => reason,
    }
}

struct Started {
    printed: Vec<Printed>,
    small_sets: Vec<String>,
    holding: Vec<bool>,
    group: Option<Group>,
    assumed: Vec<Printed>,
    violated: Option<String>,
    failed: Option<(u32, Bail)>,
    config_error: Option<String>,
    exception: Option<String>,
    delegated: Option<(u32, Bail)>,
    definitions: Vec<StartupEvaluation>,
}

mod unconfirmed {
    use super::{Reporter, Started};

    pub(super) struct Unconfirmed(Started);

    impl Unconfirmed {
        pub(super) fn new(started: Started) -> Unconfirmed {
            Unconfirmed(started)
        }

        pub(super) fn confirm(self, reporter: &mut dyn Reporter) -> Result<Started, String> {
            reporter.confirm_startup(&self.0.definitions)?;
            Ok(self.0)
        }
    }
}
use unconfirmed::Unconfirmed;

/// Why the engine declines a substitute it stops at its depth bound as it starts, where TLC may
/// overflow its stack, which ends its startup (EC.SYSTEM_STACK_OVERFLOW).
pub const TOO_DEEP_SUBSTITUTE: &str =
    "unsupported: a substitute whose recursion may overflow TLC's stack as it starts";

const SUBSTITUTE_RECURSION: u32 = 50;

enum RefusedStartup {
    Definition(usize),
    Substitute(usize),
}

fn run_startup(
    machine: &mut Machine<'_>,
    startup: &Startup,
    settings: &Settings,
    skip_assumptions: bool,
    reporter: &mut dyn Reporter,
    refused: &mut Option<RefusedStartup>,
) -> Outcome<Unconfirmed> {
    let is_native = settings.is_violation_reported;
    let take = |machine: &mut Machine<'_>| {
        std::mem::take(&mut machine.output)
            .into_iter()
            .filter(|printed| !matches!(printed, Printed::InitialStates(_)))
            .collect::<Vec<_>>()
    };
    machine.is_processing_constants = true;
    for evaluate in &startup.substitutes {
        let result = evaluate(machine);
        if !is_native {
            machine.is_processing_constants = false;
            result?;
        } else if let Err(Bail(crate::machine::TOO_DEEP)) = result {
            machine.is_processing_constants = false;
            return Err(Bail(TOO_DEEP_SUBSTITUTE));
        }
    }
    // How deep TLC's stack lets a recursion that ends go depends on its body, not on how many
    // calls nest: under a 2 MB thread stack `S(n) == IF n = 0 THEN 0 ELSE S(n - 1) + 1`
    // evaluates at 900 calls and overflows at 1,000, `F[i \in Nat]` of the same shape overflows
    // at 800, and one whose body reaches the next call through eight operators overflows at 150.
    for (position, evaluate) in startup.recursive_substitutes.iter().enumerate() {
        let output_at = machine.output.len();
        let result = machine.within_recursion(SUBSTITUTE_RECURSION, |machine| evaluate(machine));
        machine.output.truncate(output_at);
        if let Err(Bail(crate::machine::TOO_DEEP)) = result {
            machine.is_processing_constants = false;
            if is_native {
                *refused = Some(RefusedStartup::Substitute(position));
            }
            return Err(Bail(TOO_DEEP_SUBSTITUTE));
        }
    }
    // `processConstantDefns`: TLC swallows whatever a constant definition throws and keeps it as
    // an operator, which evaluates it again, with its effects, at every use. The engine keeps no
    // value of one that fails before it sets any register, and evaluates it again at each use,
    // where it reads no state, so prints and draws as it did here and fails again.
    let mut definitions = Vec::with_capacity(startup.definitions.len());
    let mut startup_values = Vec::with_capacity(startup.definitions.len());
    let mut failed_dependents = Vec::new();
    for (position, definition) in startup.definitions.iter().enumerate() {
        evaluate_dependents(
            machine,
            startup,
            position,
            &definitions,
            &mut failed_dependents,
            reporter,
        )?;
        if definition.left.is_some() {
            let before = machine.effects();
            let printed = machine
                .output
                .iter()
                .filter(|event| matches!(event, Printed::Values(_)))
                .count();
            let Some(left) = is_native
                .then(|| reporter.computes_left_startup(position, printed, before.1))
                .flatten()
            else {
                *refused = Some(RefusedStartup::Definition(position));
                return Err(Bail(LEFT_STARTUP));
            };
            machine.output.extend(
                (0..left.prints).map(|_| Printed::Values(crate::machine::Prints::unworded())),
            );
            machine.random = JavaRandom::from_state(left.random);
            definitions.push(StartupEvaluation {
                check: if left.failed {
                    StartupCheck::Failing
                } else {
                    StartupCheck::None
                },
                unworded: false,
                warnings: Vec::new(),
                prints: left.prints,
                drew: left.random != before.1,
                has_effects: machine.effects() != before,
            });
            startup_values.push(if left.failed { NO_VALUE } else { TRUE });
            continue;
        }
        let is_retried = definition.is_retried
            && (settings.is_failed_startup_retried || is_native && definition.is_closed);
        let output_at = machine.output.len();
        let before = machine.effects();
        let result = evaluate_retried(
            machine,
            definition,
            is_retried,
            Some(&mut || reporter.computes_startup_print(position)),
        );
        if machine.effects() != before
            && startup.predicates.iter().any(|predicate| {
                predicate.is_state_level && predicate.startup_position == Some(position)
            })
        {
            return Err(Bail(STATE_LEVEL_PREDICATE));
        }
        let warned = machine.output[output_at..]
            .iter()
            .any(|event| matches!(event, Printed::Warning(_)));
        let unworded = machine.output[output_at..]
            .iter()
            .any(|event| matches!(event, Printed::Values(prints) if prints.is_unworded()));
        let mut is_limited = false;
        let value = match result {
            Ok(value) => value,
            Err(bail)
                if definition.is_warning_only
                    && (!is_engine_limit(bail.0)
                        || bail.0 == crate::compile::LAZY_FUNCTION_WARNING)
                    && machine.effects() == before =>
            {
                NO_VALUE
            }
            Err(bail)
                if definition.is_warning_only
                    && is_engine_limit(bail.0)
                    && !warned
                    && machine.effects() == before =>
            {
                is_limited = true;
                NO_VALUE
            }
            Err(Bail("variable not assigned"))
                if is_native
                    && settings.is_failed_startup_retried
                    && definition.once.is_some()
                    && !definition.is_named_at_startup
                    && machine.effects().2 == before.2 =>
            {
                NO_VALUE
            }
            Err(bail) if bail.0 == crate::compile::builtins::UNNUMBERED_MODEL_VALUE => {
                return Err(bail);
            }
            Err(_) => {
                return Err(Bail(
                    "unsupported: a definition TLC computes at startup that fails there",
                ));
            }
        };
        let check = if is_limited {
            StartupCheck::Limited
        } else if value == NO_VALUE && definition.is_warning_only && !warned {
            StartupCheck::Unwarned
        } else if value == NO_VALUE && !definition.is_kept_lazy {
            StartupCheck::Failing
        } else {
            StartupCheck::None
        };
        definitions.push(StartupEvaluation {
            check,
            unworded,
            warnings: machine.output[output_at..]
                .iter()
                .filter_map(|event| match event {
                    Printed::Warning(warning) => Some(warning.clone()),
                    _ => None,
                })
                .collect(),
            prints: machine.output[output_at..]
                .iter()
                .filter(|event| matches!(event, Printed::Values(_)))
                .count(),
            drew: machine.random.state() != before.1,
            has_effects: machine.effects() != before,
        });
        // TLC keeps no value of one that failed (`processConstantDefns`): every use evaluates it
        // again, though one before computed it (`Machine::constant_once`).
        if value == NO_VALUE
            && let Some(once) = definition.once
        {
            machine.onces[once] = crate::machine::RETRIED_ONCE;
        }
        startup_values.push(value);
    }
    evaluate_dependents(
        machine,
        startup,
        startup.definitions.len(),
        &definitions,
        &mut failed_dependents,
        reporter,
    )?;
    probe_registers(machine, startup, reporter)?;
    machine.is_processing_constants = false;
    for ((name, value), definition) in machine
        .program
        .debug_startup_names
        .iter()
        .zip(&startup_values)
        .zip(&startup.definitions)
    {
        if *value != NO_VALUE && definition.left.is_none() && !definition.is_kept_lazy {
            machine.debug_constants.push((name.clone(), *value));
        }
    }
    machine.startup_values = Some(startup_values);
    // `getConstantValue`: TLC keeps a definition that fails to evaluate as an operator.
    let mut holding = Vec::with_capacity(startup.predicates.len());
    for predicate in &startup.predicates {
        // A dependent that failed as TLC computed it, printing or drawing, is kept as an operator,
        // which `processConfigInvariants` and its kin take without evaluating it again, so without
        // the prints of the failed definition it names, which the engine doesn't follow.
        if failed_dependents.contains(&predicate.definition)
            && predicate.form != PredicateForm::Conjunct
        {
            return Err(Bail(
                "unsupported: a definition TLC computes at startup that fails there, named in the configuration",
            ));
        }
        // `processConfigInvariants` and its kin read the value `processConstantDefns` kept: of a
        // definition that failed there, the OpDefNode, which they take as an action without
        // evaluating it again, so without its prints.
        if let Some(position) = predicate.startup_position
            && definitions[position].failed()
            && predicate.form != PredicateForm::Conjunct
        {
            // Initial-state replay walks the conjuncts and retains each active guard on the stack.
            if matches!(
                predicate.form,
                PredicateForm::Definition | PredicateForm::Specification
            ) && (definitions[position].drew
                || definitions[position].prints > 0 && predicate.kind != "initial predicate")
            {
                return Err(Bail(
                    "unsupported: a definition TLC computes at startup that prints or draws and fails there, named as the initial predicate, the next-state relation or the specification",
                ));
            }
            holding.push(false);
            continue;
        }
        // One `getLevelBound` takes for a state's TLC doesn't compute, but checks in each state:
        // as the engine computes it, a failure, which TLC swallows where it computes one, and
        // TRUE, which TLC skips but for an invariant, it warns of, read the same, without an
        // effect TLC would have in each state (`tla_ir::StartupPredicate::is_state_level`).
        if predicate.is_state_level {
            if let Some(position) = predicate.startup_position
                && (definitions[position].failed() || definitions[position].has_effects)
            {
                return Err(Bail(STATE_LEVEL_PREDICATE));
            }
            let before = machine.effects();
            let result = (predicate.evaluate)(machine);
            if machine.effects() != before {
                return Err(Bail(STATE_LEVEL_PREDICATE));
            }
            match result {
                Ok(value) if value == TRUE && predicate.kind != "invariant" => holding.push(true),
                Err(bail) if !is_engine_limit(bail.0) => holding.push(false),
                Err(bail) if bail.0 != crate::machine::TOO_DEEP => return Err(bail),
                _ => return Err(Bail(STATE_LEVEL_PREDICATE)),
            }
            continue;
        }
        let value = match (predicate.evaluate)(machine) {
            Ok(value) => value,
            // A recursion past the engine's depth, which TLC computes or overflows on: it
            // swallows the StackOverflowError as it computes its constants (a `Throwable`) and
            // keeps the definition as an operator, which the engine evaluates where it is used,
            // and stops at again, where the evaluator of failures finds whether it ends.
            Err(Bail(crate::machine::TOO_DEEP)) if predicate.form != PredicateForm::Conjunct => {
                holding.push(false);
                continue;
            }
            Err(bail) if is_engine_limit(bail.0) => return Err(bail),
            // TLC takes a conjunct of the specification it fails to compute as part of the
            // initial predicate.
            Err(_) if predicate.form == PredicateForm::Conjunct => {
                return Err(Bail(
                    "unsupported: a constant conjunct of the specification that fails at startup",
                ));
            }
            Err(_) => {
                holding.push(false);
                continue;
            }
        };
        let format = |machine: &Machine<'_>| {
            if !machine.program.holds_collapsed()
                && predicate
                    .startup_position
                    .is_some_and(|index| !definitions[index].failed())
                && !matches!(
                    predicate.construction,
                    tla_values::print::Construction::Held
                )
            {
                let mut text = Vec::new();
                if tla_values::print::write_constructed(
                    &machine.store,
                    value,
                    &predicate.construction,
                    true,
                    &mut text,
                ) {
                    return Ok(tla_values::print::java_text(&text));
                }
            }
            if tla_values::print::is_printable(&machine.store, value)
                && !machine.program.holds_collapsed()
            {
                tla_values::print::format_value(&machine.store, value)
            } else {
                Err(Bail(
                    "unsupported: printing a value whose text depends on how TLC built it",
                ))
            }
        };
        let name = &predicate.name;
        let kind = &predicate.kind;
        let message = match predicate.form {
            PredicateForm::Predicate | PredicateForm::Conjunct if value == TRUE => {
                holding.push(true);
                continue;
            }
            PredicateForm::Conjunct if value == FALSE => {
                format!("The spec is trivially false because {name} is false.")
            }
            PredicateForm::Conjunct => format!(
                "The operator {name}, which equals {},\ncannot be used as a {kind}",
                format(machine)?
            ),
            PredicateForm::Predicate => {
                format!("The {kind} of {name} is equal to {}", format(machine)?)
            }
            PredicateForm::Definition => format!("The {kind} {name} cannot be a constant."),
            PredicateForm::Specification => {
                format!("The value of {name} is equal to {}", format(machine)?)
            }
        };
        return Ok(Unconfirmed::new(Started {
            printed: take(machine),
            small_sets: Vec::new(),
            holding,
            group: None,
            assumed: Vec::new(),
            violated: None,
            failed: None,
            config_error: Some(message),
            exception: None,
            delegated: None,
            definitions,
        }));
    }
    let symmetry = match &startup.symmetry {
        Some(symmetry) => symmetry_group(machine, symmetry)?,
        None => Ok((None, Vec::new())),
    };
    if let Err(failure) = symmetry {
        return Ok(Unconfirmed::new(Started {
            printed: take(machine),
            small_sets: Vec::new(),
            holding,
            group: None,
            assumed: Vec::new(),
            violated: None,
            failed: None,
            config_error: None,
            exception: Some(failure.to_owned()),
            delegated: None,
            definitions,
        }));
    }
    let Ok((group, small_sets)) = symmetry else {
        unreachable!("a symmetry that failed has been reported")
    };
    // `Tool.getActions` follows `TLCStateMut.setTool`, which builds the group.
    if let Some(failure) = startup.next_failure.as_ref().map_err(|&bail| bail)? {
        return Ok(Unconfirmed::new(Started {
            printed: take(machine),
            small_sets,
            holding,
            group: None,
            assumed: Vec::new(),
            violated: None,
            failed: None,
            config_error: None,
            exception: Some(failure.clone()),
            delegated: None,
            definitions,
        }));
    }
    if let Some((before, after)) = startup.split_random {
        if machine.random.state() != before {
            return Err(Bail(
                "unsupported: action bounds split from a different random generator state",
            ));
        }
        machine.random = JavaRandom::from_state(after);
    }
    let printed = take(machine);
    let assumed = if skip_assumptions {
        Assumed {
            violated: None,
            failed: None,
            delegated: None,
        }
    } else {
        // TLC checks the assumptions once its model checker is built, before it finds a state:
        // TLCGet("distinct") is 0 and TLCGet("diameter") the level of its empty trace, 1
        // (`ModelChecker.modelCheck`, `TLCTrace.getLevelForReporting`). A simulation has no
        // model checker, and its main thread reads the diameter as 0, which the simulation set.
        let zero = machine.store.int(0)?;
        let one = machine.store.int(1)?;
        machine.set_slot(DISTINCT_SLOT, zero);
        if !machine.simulation.is_simulated {
            machine.set_slot(crate::compile::DIAMETER_SLOT, one);
        }
        for slot in [
            crate::compile::GENERATED_SLOT,
            crate::compile::QUEUE_SLOT,
            crate::compile::INITIAL_SLOT,
        ] {
            machine.set_slot(slot, zero);
        }
        // TLC evaluates the assumptions in an empty state, whose Trace is its record where the
        // spec has no variables and fails otherwise (`TLCExt.getTrace`).
        let kept = machine.trace_epoch;
        if machine.program.trace_record.is_some() {
            machine.set_slot(TRACE_SLOT, tla_values::store::EMPTY_TUPLE);
            machine.trace_epoch = Some(u64::MAX);
        }
        machine.dfid_waiting_for_worker = settings.dfid.is_some();
        let assumed = check_assumptions(machine, startup, 0, is_native);
        machine.trace_epoch = kept;
        assumed?
    };
    Ok(Unconfirmed::new(Started {
        printed,
        small_sets,
        holding,
        group,
        assumed: take(machine),
        violated: assumed.violated,
        failed: assumed.failed,
        config_error: None,
        exception: None,
        delegated: assumed.delegated,
        definitions,
    }))
}

// `processConstantDefns` computes each constant definition that reaches TLCSet as TLC starts,
// before it has a checker, where TLCSet of a number throws, and the front end counts it
// state-level, so that the engine computes it at each use instead: alike where TLC fails there
// before any effect, which it swallows and computes the definition at each use too, or completes
// without one, keeping a value the engine computes the same at each use
// (`tla_ir::Startup::register_probes`). The engine computes each as TLC does there, stopping at
// its TLCSet (`PROBED_REGISTER_FAILS` for a key TLC throws on), and keeps nothing of it: one that
// had an effect or a warning first, met a limit of the engine's, or completed to a value TLC may
// hold lazy and convert with effects (`evalConstantDefn`'s `deepNormalize`) declines. One that met
// a limit of the engine's before any effect, as comparing a record with a tuple or building
// `0..2147483647`, answers where the reporter's evaluator, computing it as TLC does there, fails
// on it before any effect with TLC's own error (`Reporter::fails_register_probe`): TLC swallows
// that failure too and computes the definition again at each use.
fn probe_registers(
    machine: &mut Machine<'_>,
    startup: &Startup,
    reporter: &mut dyn Reporter,
) -> Outcome<()> {
    for (position, probe) in startup.register_probes.iter().enumerate() {
        let Ok(evaluate) = probe else {
            return Err(Bail(PROBED_REGISTER_SET));
        };
        let before = machine.effects();
        let output_at = machine.output.len();
        machine.is_probing_registers = true;
        machine.has_probed_unset_register = false;
        let result = evaluate(machine);
        machine.is_probing_registers = false;
        if startup.is_probe_assumed_once
            && machine.effects().2 == before.2
            && !machine.has_probed_unset_register
            && result.is_ok_and(|value| {
                matches!(
                    machine.store.kind_of(value),
                    KIND_BOOL | KIND_INT | KIND_STRING
                )
            })
        {
            machine.random = JavaRandom::from_state(before.1);
            machine.output.truncate(output_at);
            continue;
        }
        let is_quiet = machine.effects() == before && machine.output.len() == output_at;
        // A computation that went past a TLCSet that set nothing and completed TLC keeps, where
        // the engine sets the register at each use.
        let is_alike = is_quiet
            && match result {
                Ok(value) => {
                    !machine.has_probed_unset_register
                        && matches!(
                            machine.store.kind_of(value),
                            KIND_BOOL | KIND_INT | KIND_STRING
                        )
                }
                Err(Bail(reason)) => {
                    reason == PROBED_REGISTER_FAILS
                        || !is_engine_limit(reason)
                        || reason != PROBED_REGISTER_SET && reporter.fails_register_probe(position)
                }
            };
        if !is_alike {
            return Err(Bail(PROBED_REGISTER_SET));
        }
    }
    Ok(())
}

// The dependents of the startup definitions TLC computes after `position` of them
// (`Startup::dependents`), each where one it names failed: TLC evaluates that one again inside
// it, which prints and draws again as it did and fails again, which TLC swallows. One that
// computes, which TLC keeps, has nothing of the failed one, or computed it this time, which the
// engine, keeping that one's value, doesn't follow; nor one that fails at a limit of the engine's
// or after it set a register, which TLC's checker doesn't hold.
//
// A failed one that failed before any effect fails again so inside it, where TLC evaluates it
// at all: TLC then computes the dependent without an effect, or fails on it without one, and
// evaluates it again at each use, which shows nothing the engine, evaluating it at each use, or
// holding the value it computes, doesn't. The configuration names such a dependent as TLC kept it
// (`processConfigInvariants`), which the engine reads by evaluating it once more: so only where
// the configuration names it is one that fails evaluated here, and declined where it printed or
// drew.
fn evaluate_dependents(
    machine: &mut Machine<'_>,
    startup: &Startup,
    position: usize,
    definitions: &[StartupEvaluation],
    failed_dependents: &mut Vec<Index>,
    reporter: &mut dyn Reporter,
) -> Outcome<()> {
    const FAILED_AGAIN: Bail =
        Bail("unsupported: a definition TLC computes at startup that fails there");
    for (order, dependent) in startup.dependents.iter().enumerate() {
        let is_configured = startup
            .predicates
            .iter()
            .any(|predicate| predicate.definition == dependent.index);
        if dependent.position != position
            || !dependent.named.iter().any(|&named| {
                definitions
                    .get(named)
                    .is_some_and(|entry| entry.failed() && (is_configured || entry.has_effects))
            })
        {
            continue;
        }
        let Ok(evaluate) = &dependent.evaluate else {
            return Err(FAILED_AGAIN);
        };
        let before = machine.effects();
        let output_at = machine.output.len();
        // A startup definition that failed, looked up again for a later module (`lookup` finds
        // no value of it), draws and prints again. A value computed this time must be cached.
        if dependent.is_repeat {
            let Err(Bail(reason)) = evaluate(machine) else {
                return Err(FAILED_AGAIN);
            };
            let after = machine.effects();
            if is_engine_limit(reason) || after.2 != before.2 {
                return Err(FAILED_AGAIN);
            }
            if after.1 != before.1
                && !reporter
                    .failing_startup_dependent(order, before.0, before.1)
                    .is_some_and(|retry| {
                        retry.random == after.1 && retry.prints == after.0 - before.0
                    })
            {
                return Err(FAILED_AGAIN);
            }
            continue;
        }
        match evaluate(machine) {
            Ok(_) if machine.effects() == before => {}
            Err(Bail(reason))
                if machine.effects() == before
                    && (UNSURE_FAILURES.contains(&reason)
                        || UNSURE_COMPARISONS.contains(&reason)
                        || LAZY_OPERAND_FAILURES.contains(&reason)) =>
            {
                if machine.output.len() != output_at {
                    return Err(FAILED_AGAIN);
                }
                let Some(left) = reporter.failing_startup_dependent(order, before.0, before.1)
                else {
                    return Err(FAILED_AGAIN);
                };
                machine.output.extend(
                    (0..left.prints).map(|_| Printed::Values(crate::machine::Prints::unworded())),
                );
                machine.random = JavaRandom::from_state(left.random);
                failed_dependents.push(dependent.index);
            }
            Err(Bail(reason)) if !is_engine_limit(reason) && machine.effects().2 == before.2 => {
                let has_effects = machine.effects() != before
                    || dependent.named.iter().any(|&named| {
                        definitions
                            .get(named)
                            .is_some_and(|entry| entry.failed() && entry.has_effects)
                    });
                if has_effects {
                    failed_dependents.push(dependent.index);
                }
            }
            Err(Bail(crate::machine::TOO_DEEP))
                if machine.effects() == before
                    && reporter
                        .failing_startup_dependent(order, before.0, before.1)
                        .is_some_and(|retry| retry.prints == 0 && retry.random == before.1) => {}
            _ => return Err(FAILED_AGAIN),
        }
    }
    Ok(())
}

struct Assumed {
    violated: Option<String>,
    failed: Option<(u32, Bail)>,
    delegated: Option<(u32, Bail)>,
}

fn check_assumptions(
    machine: &mut Machine<'_>,
    startup: &Startup,
    from: usize,
    is_native: bool,
) -> Outcome<Assumed> {
    let mut assumed = Assumed {
        violated: None,
        failed: None,
        delegated: None,
    };
    for (position, (evaluate, name, node)) in startup.assumptions.iter().enumerate().skip(from) {
        machine.existing_serialize_file = None;
        match crate::context::holds(machine, evaluate) {
            Ok(true) => {}
            Ok(false) => {
                machine.debug_assumption(*node);
                assumed.violated = Some(name.clone());
                break;
            }
            Err(bail)
                if is_native
                    && (is_engine_limit(bail.0)
                        || UNSURE_FAILURES.contains(&bail.0)
                        || UNSURE_COMPARISONS.contains(&bail.0)) =>
            {
                assumed.delegated = Some((position as u32, bail));
                break;
            }
            Err(bail) if is_engine_limit(bail.0) && !is_native => return Err(bail),
            Err(bail) => {
                assumed.failed = Some((position as u32, bail));
                break;
            }
        }
    }
    Ok(assumed)
}

type SymmetryGroup = (Option<Group>, Vec<String>);

// The group of the SYMMETRY definition's value as `Tool.getSymmetryPerms` builds it, none where
// it has no permutation but the identity, and the sets it permutes that TLC warns hold fewer than
// two elements: all of them where there are as many as permutations, or else each set TLC checks
// that holds no model value the group moves. Or the exception TLC throws first: on a value that
// isn't a set of function records, and, where it builds the group of fewer than two permutations,
// on the capacity `MVPerms.permutationSubgroup` gives its set of them.
fn symmetry_group(
    machine: &mut Machine<'_>,
    symmetry: &StartupSymmetry,
) -> Outcome<Result<SymmetryGroup, &'static str>> {
    let value = (symmetry.definition)(machine)?;
    if let Some(failure) = symmetry.failure {
        return Ok(Err(failure));
    }
    let store = &machine.store;
    if store.kind_of(value) != KIND_SET {
        return Ok(Err(crate::context::NOT_A_SET_OF_FUNCTIONS));
    }
    let count = store.size_of(value);
    // An empty set TLC may hold otherwise than as a set enumeration, as `2..1`, which TLC rejects
    // as no set of functions, where it counts the arguments of one it holds so.
    if count == 0 && !symmetry.is_enumerated {
        return Err(Bail(
            "an empty symmetry TLC may not hold as a set enumeration",
        ));
    }
    if count > 0 && symmetry.elements == SymmetryElements::Other {
        return Ok(Err(crate::context::NOT_FUNCTION_RECORDS));
    }
    let mut permutations = None;
    let is_function_records = matches!(
        symmetry.elements,
        SymmetryElements::FunctionRecords | SymmetryElements::DomainArrays
    );
    if !is_function_records {
        if (0..count).any(|index| {
            let element = store.element_at(value, index);
            matches!(store.kind_of(element), KIND_FUNCTION | KIND_TUPLE)
                && store.size_of(element) == 0
        }) {
            return Err(Bail(
                "an empty symmetry function TLC may hold as a tuple or a record",
            ));
        }
        permutations = Some(get_permutations(&mut machine.store, value)?);
    }
    let names = |sets: Vec<&(String, Option<Eval>)>| {
        sets.into_iter().map(|(name, _)| name.clone()).collect()
    };
    let permuted = symmetry.permuted_sets.len();
    if permuted >= count as usize && permuted > 0 {
        return Ok(Ok((None, names(symmetry.permuted_sets.iter().collect()))));
    }
    if count <= 1 {
        if !symmetry.is_enumerated || machine.simulation.is_simulated {
            return Err(Bail(
                "a symmetry of fewer than two functions TLC may not enumerate",
            ));
        }
        return Ok(Err(crate::context::FEW_PERMUTATIONS));
    }
    if let Some(failure) = interval_permutation_failure(machine, symmetry, value)? {
        return Ok(Err(failure));
    }
    let permutations = match permutations {
        Some(permutations) => permutations,
        None => match get_permutations(&mut machine.store, value) {
            // `MVPerms.permutationSubgroup` reads each function's domain array, which an
            // interval's function hasn't, so only where every function holds one does TLC fail
            // with its own message on a pair that isn't of model values.
            Err(Bail(NOT_MODEL_VALUES)) if symmetry.elements == SymmetryElements::DomainArrays => {
                return Ok(Err(crate::context::NOT_MODEL_VALUES));
            }
            permutations => permutations?,
        },
    };
    let group = close_group(permutations);
    let moved: HashSet<Id> = group
        .iter()
        .flat_map(|permutation| permutation.values().copied())
        .collect();
    let mut small = Vec::new();
    for set in &symmetry.permuted_sets {
        let Some(operand) = &set.1 else { continue };
        let value = operand(machine)?;
        let store = &machine.store;
        if store.kind_of(value) == KIND_SET
            && !(0..store.size_of(value))
                .any(|index| moved.contains(&store.element_at(value, index)))
        {
            small.push(set);
        }
    }
    Ok(Ok(((!group.is_empty()).then_some(group), names(small))))
}

// `MVPerms.permutationSubgroup` over the symmetry's functions in TLC's order, where the engine
// knows how TLC builds each (`StartupSymmetry::members`): it reads the domain array of each, which
// is null for one it builds over an interval, and fails at a value that isn't a model value. Two
// functions of one size, one of them over an interval, TLC may fail to compare as it unites or
// sorts them, which the engine declines.
fn interval_permutation_failure(
    machine: &mut Machine<'_>,
    symmetry: &StartupSymmetry,
    value: Id,
) -> Outcome<Option<&'static str>> {
    if symmetry.members.is_empty() {
        return Ok(None);
    }
    let mut members: Vec<(Id, bool)> = Vec::with_capacity(symmetry.members.len());
    for (evaluate, is_interval) in &symmetry.members {
        members.push((evaluate(machine)?, *is_interval));
    }
    let store = &machine.store;
    for &(function, is_interval) in &members {
        if members.iter().any(|&(other, is_other_interval)| {
            is_other_interval != is_interval && store.size_of(other) == store.size_of(function)
        }) {
            return Err(Bail(
                "unsupported: a symmetry of functions over an interval and others of their size",
            ));
        }
    }
    for index in 0..store.size_of(value) {
        let function = store.element_at(value, index);
        let Some(&(_, is_interval)) = members.iter().find(|&&(member, _)| member == function)
        else {
            return Err(Bail(
                "unsupported: a symmetry function the engine doesn't place",
            ));
        };
        if is_interval {
            return Ok(Some(crate::context::INTERVAL_DOMAIN));
        }
        for position in 0..store.size_of(function) {
            let key = store.peek_key(function, position);
            let image = store.get_range_value(function, position);
            if !key.is_some_and(|key| store.is_model_id(key)) || !store.is_model_id(image) {
                return Ok(Some(crate::context::NOT_MODEL_VALUES));
            }
        }
    }
    Ok(None)
}

pub(crate) fn startup_values(
    machine: &mut Machine<'_>,
    context: &EngineContext,
) -> Outcome<Vec<Id>> {
    if let Some(values) = &machine.startup_values {
        return Ok(values.clone());
    }
    let output_at = machine.output.len();
    machine.is_processing_constants = true;
    machine.is_starting = true;
    let values = context
        .startup
        .definitions
        .iter()
        .map(|definition| {
            let value = evaluate_retried(machine, definition, definition.is_retried, None)?;
            if value == NO_VALUE
                && let Some(once) = definition.once
            {
                machine.onces[once] = crate::machine::RETRIED_ONCE;
            }
            Ok(value)
        })
        .collect();
    machine.is_processing_constants = false;
    machine.is_starting = false;
    let output = machine.output.split_off(output_at);
    machine.output.extend(
        output
            .into_iter()
            .filter(|event| !matches!(event, Printed::Warning(_))),
    );
    values
}

// The failures TLC may not have where the engine has them: it enumerates some sets TLC tests an
// element of part by part, as `Nat \cap S` by S, and it tests a set operation's operand for a set
// where TLC may never test it for an element.
const UNSURE_FAILURES: &[&str] = &[
    "a tuple pattern with an ambiguous physical class",
    crate::compile::lazy::INFINITE_DOMAIN,
    crate::compile::INFINITE_BOUND,
    crate::compile::NON_SET_OPERAND,
    // The store compares a typed model value with any other value, which TLC doesn't where it
    // compares within a value it keeps lazy (`UserValue.equals` puts any model value first).
    "typed model value",
];

// The failures at an operand of a set TLC builds lazily, without looking at it, which the
// engine checks or enumerates as it builds the set (`SetPredValue`, `SetOfTuplesValue`,
// `SetOfRcdsValue`, `SetOfFcnsValue`, `FcnLambdaValue`, `UnionValue`, `SubsetValue`).
const LAZY_OPERAND_FAILURES: &[&str] = &[
    "filtered a non-set",
    "enumerated a non-set",
    "a product of a non-set",
    "a record set of a non-set",
    "a function over a non-set",
    "a function set of non-sets",
    "a function set over a non-set domain",
    "expected a set",
];

// The store sorts every set it builds, where TLC holds a set enumeration as built, searches it
// element by element, and streams a lazy set's elements, so TLC may never compare the two values
// the engine can't: `1 \in {IF x = 1 THEN 1 ELSE "a" : x \in 1..2}` holds, and
// `"a" \in UNION {1..2, {"a"}}` asks the smaller set first.
const UNSURE_COMPARISONS: &[&str] = &[
    "values TLC can't compare",
    "equality of values TLC can't compare",
];

// `processConstantDefns` computes the definition once for each name substituted by it, and keeps
// the value of the last computation that didn't fail, else its lookup finds the entry.
fn evaluate_with_fallback(
    machine: &mut Machine<'_>,
    definition: &StartupDefinition,
    computations: u32,
    entry: Id,
) -> Outcome<Id> {
    let Some(once) = definition.once else {
        return Err(Bail(
            "unsupported: a definition TLC computes at startup that fails there",
        ));
    };
    let mut kept = None;
    for _ in 0..computations {
        machine.onces[once] = crate::memo::EMPTY;
        match (definition.evaluate)(machine) {
            Ok(value) => kept = Some(value),
            Err(Bail(reason)) if !is_engine_limit(reason) => {}
            Err(bail) => return Err(bail),
        }
    }
    let value = kept.unwrap_or(entry);
    machine.onces[once] = value;
    Ok(value)
}

fn evaluate_retried(
    machine: &mut Machine<'_>,
    definition: &StartupDefinition,
    is_retried: bool,
    computes_print: Option<&mut dyn FnMut() -> Option<Vec<tla_ir::RuntimeWarning>>>,
) -> Outcome<Id> {
    if let Some((computations, entry)) = definition.fallback {
        return evaluate_with_fallback(machine, definition, computations, entry);
    }
    let before = machine.effects();
    let output_at = machine.output.len();
    let result = match (definition.evaluate)(machine) {
        Ok(value) if value != NO_VALUE && machine.store.is_lazy_over_non_set(value) => {
            Err(tla_values::store::NON_SET_LAZY_FUNCTION)
        }
        result => result,
    };
    // `TLC.PrintT` prints its argument and gives TRUE. Where the engine stops computing the
    // argument before any effect or print, at a limit of its own or at a failure of a
    // value it computes where TLC keeps it lazy, and the reporter's evaluator, which holds
    // the values TLC keeps lazy as TLC does, computes it (`Reporter::computes_startup_print`),
    // that evaluator words the print, and confirms it computes it again in the startup
    // (`Reporter::confirm_startup`). The warnings TLC prints as it computes the argument
    // (an EXCEPT of a field the value lacks) are the evaluator's, which computes all of it,
    // in place of those the engine printed before it stopped.
    let is_print_computed = result.is_err()
        && is_retried
        && definition.is_pure_print
        && machine.effects() == before
        && machine.output[output_at..]
            .iter()
            .all(|event| matches!(event, Printed::Warning(_)));
    if let Some(once) = definition.once
        && is_print_computed
        && let Some(warnings) = computes_print.and_then(|computes| computes())
    {
        machine.output.truncate(output_at);
        machine
            .output
            .extend(warnings.into_iter().map(Printed::Warning));
        machine
            .output
            .push(Printed::Values(crate::machine::Prints::unworded()));
        machine.onces[once] = TRUE;
        return Ok(TRUE);
    }
    match result {
        // A print or a draw before the failure TLC has again at each use, where it evaluates the
        // definition again, in the same order, from the same generator the engine draws from;
        // but a register it sets as it processes the spec is none of its checker's, and another
        // constant definition that names it has them again as TLC starts.
        Err(Bail(reason))
            if is_retried
                && (!is_engine_limit(reason)
                    || definition.has_failing_set_print
                    || !definition.is_warning_only
                    || machine.output[output_at..]
                        .iter()
                        .any(|event| matches!(event, Printed::Warning(_))))
                && (machine.effects() == before
                    || machine.effects().2 == before.2 && !definition.is_named_at_startup) =>
        {
            Ok(NO_VALUE)
        }
        Err(Bail(reason))
            if is_retried
                && definition.is_direct_infinite_operation
                && matches!(
                    reason,
                    ENUMERATED_INT | ENUMERATED_NAT | ENUMERATED_STRING | ENUMERATED_SEQ
                )
                && machine.effects() == before =>
        {
            Ok(NO_VALUE)
        }
        result => result,
    }
}

pub(crate) fn chosen_values(machine: &mut Machine<'_>, context: &EngineContext) -> Vec<(u32, Id)> {
    context
        .choices
        .iter()
        .filter_map(|(index, evaluate)| Some((*index, evaluate(machine).ok()?)))
        .collect()
}

fn share_startup(machine: &mut Machine<'_>, context: &EngineContext) -> Outcome<SharedStates> {
    let values = startup_values(machine, context)?;
    if values.contains(&NO_VALUE) {
        return Err(Bail(
            "unsupported: a startup definition that failed, in a shared row",
        ));
    }
    let mut encoder = SharedEncoder::new(&machine.store);
    encoder.encode(&machine.store, &values)?;
    Ok(encoder.finish())
}

pub(crate) fn start(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    settings: &Settings,
    reporter: &mut dyn Reporter,
    dfid_rejection: Option<bool>,
) -> Result<Option<Group>, Box<SearchOutcome>> {
    for (node, value) in &machine.program.delegated {
        if value.get().is_none() {
            let holds = reporter
                .check_constant(*node)
                .map_err(|reason| Box::new(SearchOutcome::Declined(reason)))?;
            let _ = value.set(holds);
        }
    }
    // TLCGet("level") is 0 while TLC starts.
    let mut refused = None;
    let startup = machine.store.int(0).and_then(|zero| {
        machine.set_slot(LEVEL_SLOT, zero);
        machine.is_starting = true;
        // TLC checks no assumption as it recovers (`ModelChecker.modelCheckImpl`).
        let started = run_startup(
            machine,
            &context.startup,
            settings,
            dfid_rejection.is_some() || settings.recover.is_some(),
            reporter,
            &mut refused,
        );
        machine.is_starting = false;
        started
    });
    let startup = match startup {
        Err(Bail(reason)) => match refused {
            Some(RefusedStartup::Substitute(position)) => {
                return Err(Box::new(SearchOutcome::SubstituteTooDeep(position)));
            }
            Some(RefusedStartup::Definition(position)) => Err(context.startup.definitions
                [position]
                .left
                .clone()
                .unwrap_or_else(|| reason.to_owned())),
            None => Err(reason.to_owned()),
        },
        Ok(unconfirmed) => unconfirmed.confirm(reporter),
    };
    let group = match startup {
        Err(reason) => return Err(Box::new(SearchOutcome::Declined(reason))),
        Ok(Started {
            failed: Some((_, Bail(reason))),
            ..
        }) if !settings.is_violation_reported => {
            return Err(Box::new(SearchOutcome::Declined(reason.into())));
        }
        Ok(started) => {
            let report = |reporter: &mut dyn Reporter, printed: &[Printed]| {
                for output in printed {
                    match output {
                        Printed::Values(values) => reporter.startup_print(&machine.store, values),
                        Printed::Warning(warning) => reporter.warning(warning),
                        Printed::InitialStates(_) => {}
                    }
                }
            };
            report(reporter, &started.printed);
            reporter.startup_predicates(&started.holding);
            if let Some(message) = started.config_error {
                return Err(Box::new(SearchOutcome::ConfigError { message }));
            }
            if !started.small_sets.is_empty() {
                reporter.symmetry_sets_too_small(&started.small_sets);
            }
            if let Some(message) = started.exception {
                return Err(Box::new(SearchOutcome::StartupException { message }));
            }
            reporter.startup_done();
            if let Some(multiple_workers) = dfid_rejection {
                return Err(Box::new(SearchOutcome::DfidUnsupported {
                    multiple_workers,
                }));
            }
            report(reporter, &started.assumed);
            let mut assumed = Assumed {
                violated: started.violated,
                failed: started.failed,
                delegated: started.delegated,
            };
            while let Some((position, bail)) = assumed.delegated {
                let delegated = match reporter.check_assumption(position) {
                    Ok(delegated) => delegated,
                    Err(reason) if bail.0 == DELEGATED_ASSUMPTION => {
                        return Err(Box::new(SearchOutcome::Declined(reason)));
                    }
                    Err(_) => {
                        assumed = Assumed {
                            violated: None,
                            failed: Some((position, bail)),
                            delegated: None,
                        };
                        break;
                    }
                };
                match delegated.holds {
                    Some(true) => {}
                    Some(false) => {
                        let (_, name, node) = &context.startup.assumptions[position as usize];
                        machine.debug_assumption(*node);
                        let name = name.clone();
                        return Err(Box::new(SearchOutcome::AssumptionViolated { name }));
                    }
                    None => {
                        return Err(Box::new(SearchOutcome::AssumptionFailed {
                            position,
                            existing_serialize_file: None,
                            failed_startup: started
                                .definitions
                                .iter()
                                .map(StartupEvaluation::failed)
                                .collect(),
                        }));
                    }
                }
                machine.random = JavaRandom::from_state(delegated.random);
                assumed = match check_assumptions(
                    machine,
                    &context.startup,
                    position as usize + 1,
                    settings.is_violation_reported,
                ) {
                    Ok(assumed) => assumed,
                    Err(Bail(reason)) => {
                        return Err(Box::new(SearchOutcome::Declined(reason.into())));
                    }
                };
                let printed = std::mem::take(&mut machine.output)
                    .into_iter()
                    .filter(|printed| !matches!(printed, Printed::InitialStates(_)))
                    .collect::<Vec<_>>();
                for output in &printed {
                    match output {
                        Printed::Values(values) => reporter.startup_print(&machine.store, values),
                        Printed::Warning(warning) => reporter.warning(warning),
                        Printed::InitialStates(_) => {}
                    }
                }
            }
            if let Some(name) = assumed.violated {
                return Err(Box::new(SearchOutcome::AssumptionViolated { name }));
            }
            if let Some((position, bail)) = assumed.failed {
                if bail == crate::dfid::NO_WORKER {
                    let (_, name, _) = &context.startup.assumptions[position as usize];
                    return Err(Box::new(SearchOutcome::DfidAssumptionRegisterFailure {
                        name: name.clone(),
                    }));
                }
                return Err(Box::new(SearchOutcome::AssumptionFailed {
                    position,
                    existing_serialize_file: machine
                        .existing_serialize_file
                        .take()
                        .filter(|(node, _)| {
                            bail.0 == crate::compile::TEXT_SERIALIZED
                                && *node == context.startup.assumptions[position as usize].2
                        })
                        .map(|(_, path)| path),
                    failed_startup: started
                        .definitions
                        .iter()
                        .map(StartupEvaluation::failed)
                        .collect(),
                }));
            }
            if context.is_diameter_searched || context.is_view_search_read {
                return Err(Box::new(SearchOutcome::Stopped {
                    reason: if context.is_diameter_searched {
                        crate::context::DIAMETER_SEARCHED
                    } else {
                        crate::context::VIEW_SEARCH_READ
                    }
                    .into(),
                    checkpoint: None,
                    collisions: 0,
                    violation: None,
                }));
            }
            started.group
        }
    };
    Ok(group)
}

fn checkpoint_unsupported(
    machine: &Machine<'_>,
    search: &Search<'_, States>,
    settings: &Settings,
) -> Option<&'static str> {
    if settings.dfid.is_some() {
        Some("unsupported: -checkpoint or -recover with -dfid")
    } else if search.graph.is_some() {
        Some("unsupported: -checkpoint or -recover with temporal properties")
    } else if !search.possible.is_empty() {
        Some("unsupported: -checkpoint or -recover with _POSSIBLE")
    } else if search.is_continued {
        Some("unsupported: -checkpoint or -recover with -continue")
    } else if search.is_trace_kept {
        Some("unsupported: -checkpoint or -recover with TLCExt's Trace")
    } else if search.dot.is_some() {
        Some("unsupported: -checkpoint or -recover with -dump dot")
    } else if !machine.registers.is_empty() {
        Some("unsupported: -checkpoint or -recover with TLCSet's registers")
    } else if !machine.tlc_caches.is_empty() {
        // TLCCache keeps the first value of each expression for the rest of the run, which a
        // search that went on from the checkpoint would evaluate again.
        Some("unsupported: -checkpoint or -recover with TLCCache's values")
    } else {
        None
    }
}

fn save_checkpoint(
    machine: &Machine<'_>,
    search: &Search<'_, States>,
    out_degrees: &[u64; OUT_DEGREE_BUCKETS],
    initial_count: u64,
    model: u64,
    to: &crate::checkpoint::CheckpointTo,
    server: Option<&crate::distributed::Coordinator>,
) -> std::io::Result<()> {
    let states = &search.states;
    let saved = crate::checkpoint::Saved {
        settings: to.settings,
        model,
        width: states.width as u64,
        key_width: states.key_width.map(|width| width as u64),
        initial_count,
        expanding: search.expanding as u64,
        level: search.level,
        depth: search.depth,
        generated: search.generated,
        initial_generated: search.initial_generated,
        chain_expansions: search.chain_expansions as u64,
        out_degrees: *out_degrees,
        ..Default::default()
    };
    crate::checkpoint::write_coordinated(
        &to.directory,
        |out| {
            crate::checkpoint::write_search(
                out,
                &saved,
                &machine.store,
                &states.parents,
                &states.fingerprints,
                &states.ids,
                &states.keys,
            )
        },
        || {
            if let Some(server) = server {
                let name = crate::checkpoint::shard_name(&to.directory, model)?;
                server.checkpoint_shards(&name, &(&states.fingerprints, states.count()))?;
            }
            Ok(())
        },
    )
}

fn restore_checkpoint(
    machine: &mut Machine<'_>,
    search: &mut Search<'_, States>,
    directory: &std::path::Path,
    model: u64,
    out_degrees: &mut [u64; OUT_DEGREE_BUCKETS],
) -> Result<(), Bail> {
    use crate::checkpoint::{file_in, read_header, read_i32, read_rows, read_u64};
    const OTHER_MODEL: &str = "unsupported: -recover from a checkpoint of another model";
    const MALFORMED: Bail = Bail("unsupported: -recover from a checkpoint it can't read");
    let file = std::fs::File::open(file_in(directory)).map_err(|_| MALFORMED)?;
    let mut input = std::io::BufReader::new(file);
    let (saved, count) = read_header(&mut input).map_err(|_| MALFORMED)?;
    let states = &mut search.states;
    let initial = states.count();
    if saved.model != model
        || saved.width != states.width as u64
        || saved.key_width != states.key_width.map(|width| width as u64)
        || saved.initial_count != initial as u64
        || saved.initial_generated != search.initial_generated
    {
        return Err(Bail(OTHER_MODEL));
    }
    if count > u32::MAX as usize {
        return Err(MALFORMED);
    }
    for index in 0..count {
        let parent = read_i32(&mut input).map_err(|_| MALFORMED)?;
        if index >= initial {
            if parent as u32 as usize >= index {
                return Err(MALFORMED);
            }
            states.parents.push(&[parent]);
        } else if parent != -1 {
            return Err(MALFORMED);
        }
    }
    for index in 0..count {
        let fingerprint = read_u64(&mut input).map_err(|_| MALFORMED)?;
        if index < initial {
            if states.fingerprints.get(index) != fingerprint {
                return Err(Bail(OTHER_MODEL));
            }
        } else {
            let Err(slot) = states.set.find(fingerprint)? else {
                return Err(MALFORMED);
            };
            states.set.insert(slot, fingerprint, index as u32)?;
            states.fingerprints.push(&[fingerprint]);
        }
    }
    read_rows(
        &mut input,
        &mut machine.store,
        &mut states.ids,
        states.width,
        count,
        initial,
    )
    .map_err(|_| MALFORMED)?;
    if let Some(width) = states.key_width {
        read_rows(
            &mut input,
            &mut machine.store,
            &mut states.keys,
            width,
            count,
            initial,
        )
        .map_err(|_| MALFORMED)?;
    }
    search.expanding = saved.expanding as usize;
    search.level = saved.level;
    search.depth = saved.depth;
    // TLC counts the states it recovered as generated, and those its workers generate after
    // (`ModelChecker.recover` sets numberOfInitialStates to the fingerprint set's size).
    search.generated = count as u64;
    search.chain_expansions = saved.chain_expansions as usize;
    // TLC's workers start their out-degree samples empty on recovery, so the summary counts only
    // the states expanded after it (`Worker`'s histogram isn't checkpointed).
    *out_degrees = [0; OUT_DEGREE_BUCKETS];
    search.reporter.recovered(
        count as u64,
        (count - search.expanding) as u64,
        saved.settings,
    );
    Ok(())
}

pub(crate) const DISTRIBUTED_WORKER_PRINT: Bail =
    Bail("unsupported: -terse output on a distributed worker's stdout");
const DISTRIBUTED_WORKER_STARTUP: Bail =
    Bail("unsupported: a distributed worker's startup with expanded values");

fn ranked_store(ir: &Ir) -> Store {
    let ranked: Vec<Vec<u16>> = (0..ir.ranked_count)
        .map(|text| ir.get_text_units(text))
        .collect();
    let mut store = Store::ranked(ranked.iter().map(Vec::as_slice));
    store.freeze_string_order();
    store
}

fn search_compiler<'a>(ir: &'a Ir, store: &'a mut Store, settings: &Settings) -> Compiler<'a> {
    let mut compiler = Compiler::new(ir, store, settings.compile);
    compiler.partition_next = settings.threads > 1
        && settings.distributed.is_none()
        && !ir.model.is_recording_graph
        && !settings.is_live_checked
        && !settings.is_debugged
        && settings.dfid.is_none();
    compiler.workers = settings.workers;
    compiler.is_native = settings.is_violation_reported;
    compiler.is_dfid = settings.dfid.is_some();
    compiler.json_files = settings.json_files.clone();
    compiler.adopter = settings.adopter.clone();
    compiler.terse_printer = settings.terse_printer.clone();
    compiler
}

pub fn search(ir: &Ir, settings: &Settings, reporter: &mut dyn Reporter) -> SearchOutcome {
    if settings.dfid.is_some() && (settings.checkpoint.is_some() || settings.recover.is_some()) {
        return SearchOutcome::Declined("unsupported: -checkpoint or -recover with -dfid".into());
    }
    let model_id = if settings.checkpoint.is_some() || settings.recover.is_some() {
        crate::checkpoint::identify(ir)
    } else {
        0
    };
    let model = &ir.model;
    let mut store = ranked_store(ir);
    let mut compiler = search_compiler(ir, &mut store, settings);
    if let Some(observer) = reporter.debugger() {
        compiler.set_debugger(observer);
    }
    let context = match EngineContext::build(&mut compiler, ir) {
        Ok(context) => context,
        Err(error) => return SearchOutcome::Declined(describe(error)),
    };
    if compiler.is_printing && compiler.is_ranking && !settings.is_violation_reported {
        return SearchOutcome::Declined("unsupported: Print with ToString".into());
    }
    if compiler.is_ranking && (settings.checkpoint.is_some() || settings.recover.is_some()) {
        return SearchOutcome::Declined(
            "unsupported: -checkpoint or -recover with strings ranked as the search goes".into(),
        );
    }
    if ir.may_read_tlc_get("config")
        && (settings.checkpoint.is_some() || settings.recover.is_some())
    {
        return SearchOutcome::Declined(
            "unsupported: -checkpoint or -recover of a spec that reads TLCGet(\"config\")".into(),
        );
    }
    if compiler.is_cached && settings.is_live_checked {
        return SearchOutcome::Declined("unsupported: TLCCache with a liveness check".into());
    }
    let dfid_will_search =
        settings.dfid.is_some() && settings.workers == 1 && !model.is_recording_graph;
    if dfid_will_search && !context.possible.is_empty() {
        return SearchOutcome::Declined("DFID with _POSSIBLE predicates".into());
    }
    if dfid_will_search && (compiler.is_diameter_read || compiler.is_distinct_read) {
        return SearchOutcome::Declined("DFID with TLCGet of diameter or distinct".into());
    }
    if dfid_will_search
        && ir.builtins.iter().any(|builtin| {
            let name = &*ir.texts[builtin.name as usize];
            name.starts_with("Json")
                || name.starts_with("ndJson")
                || matches!(
                    name,
                    "TLCSet"
                        | "TLCGetAndSet"
                        | "RandomElement"
                        | "RandomSubset"
                        | "RandomSetOfSubsets"
                        | "RandomSubsetSet"
                        | "TestRandomSetOfSubsets"
                )
        })
    {
        return SearchOutcome::Declined(
            "DFID with random draws, register writes, or JSON files".into(),
        );
    }
    let has_adopted_constants = !compiler.adopted.is_empty();
    let portable_startup = !compiler.is_printing && !has_adopted_constants;
    let is_distinct_read = compiler.is_distinct_read;
    let is_count_read = compiler.is_count_read;
    let is_trace_read = compiler.is_trace_read;
    let is_cached = compiler.is_cached || compiler.is_tlc_cache_used;
    let is_ranking = compiler.is_ranking;
    let is_printing = compiler.is_printing;
    let is_warning = compiler.is_warning;
    let is_lambda_built = compiler.is_lambda_built;
    let is_picking = compiler.is_picking;
    let is_compiled_cached = compiler.is_cached;
    let is_tlc_cache_used = compiler.is_tlc_cache_used;
    let is_effect_past_startup = compiler.is_printing_past_startup;
    let startup_effect_onces = std::mem::take(&mut compiler.startup_effect_onces);
    let is_debugged = compiler.is_debugged() || settings.is_debugged;
    let program = Program {
        evaluation_budget: settings.test_evaluations,
        ..compiler.finish()
    };
    let mut machine = Machine::new(&program, store);
    let memo_entries = settings.test_memo_entries.unwrap_or(MAXIMUM_ENTRIES);
    machine.limit_memo(memo_entries);
    let dfid_rejection = settings.dfid.and({
        if settings.workers != 1 {
            Some(true)
        } else if model.is_recording_graph {
            Some(false)
        } else {
            None
        }
    });
    let group = match start(&mut machine, &context, settings, reporter, dfid_rejection) {
        Ok(group) => group,
        Err(outcome) => return *outcome,
    };
    let startup_register_writes = machine.registers.writes;
    let is_printing_on = is_printing
        && (is_effect_past_startup
            || startup_effect_onces.iter().any(|&once| {
                matches!(
                    machine.onces[once],
                    crate::memo::EMPTY | crate::machine::RETRIED_ONCE
                )
            }));
    let is_pipelined = !is_debugged
        && settings.dfid.is_none()
        && !is_warning
        && !is_printing_on
        && !is_lambda_built
        && !is_compiled_cached
        && !is_distinct_read
        && context.view.is_none()
        && model.startup.symmetry.is_none()
        && !settings.is_live_checked;
    let distributed_safety = settings.distributed.is_some() && model.live_formula.is_empty();
    let coordinator_registers = settings.distributed.is_some()
        && !model.live_formula.is_empty()
        && ir.may_access_registers();
    let thread_count = if is_debugged || coordinator_registers {
        1
    } else {
        settings
            .threads
            .min(std::thread::available_parallelism().map_or(1, std::num::NonZero::get))
    };
    let shareable = !is_debugged
        && !settings.is_debugged
        && !is_ranking
        && !is_picking
        && !is_printing_on
        && !is_lambda_built
        && !is_compiled_cached
        && !is_distinct_read
        && !settings.is_continued
        && !is_trace_read
        && !settings.is_dot_dumped
        && !(model.is_recording_graph && settings.test_live_check_at.is_some())
        && !(model.is_recording_graph && context.is_live_registered)
        && context.possible.is_empty();
    let shards = settings
        .distributed
        .as_ref()
        .filter(|server| server.shard_count() > 0);
    let reads_tuple_class = program.reads_tuple_class || tla_values::written::is_terse();
    let is_shared = shareable
        && !tla_values::written::is_terse()
        && !(program.reads_tuple_class
            && (settings.test_evaluations.is_some() || settings.test_progress_at.is_some()))
        && !(settings.is_live_checked
            && (settings.is_fingerprint_verified || settings.test_evaluations.is_some()))
        && thread_count > 1
        && shards.is_none();
    // The threads share the initial states where they compute them as one thread does.
    let is_init_shared = is_shared
        && settings.dfid.is_none()
        && settings.distributed.is_none()
        && settings.recover.is_none()
        && settings.spill.is_none()
        && settings.test_evaluations.is_none()
        && !is_count_read
        && !program.reads_initial_phase
        && !ir.may_access_registers();
    let distributed = settings.distributed.as_deref().filter(|_| {
        shareable
            && !reads_tuple_class
            && !coordinator_registers
            && !settings.is_live_checked
            && portable_startup
            && program.delegated.is_empty()
            && !settings.is_fingerprint_verified
            && settings.test_evaluations.is_none()
            && settings.test_progress_at.is_none()
    });
    // TLCCache caches (TLC keeps one cache for the run, which the search's machine holds, and fills
    // it in the order it first evaluates each expression), or anything prints, draws or reads or
    // sets TLC's registers: a helper machine has none of the search's registers or generator.
    let atom_threads = if is_ranking
        || is_printing_on
        || is_lambda_built
        || is_tlc_cache_used
        || reads_tuple_class
    {
        1
    } else {
        thread_count
    };
    let startup_random = machine.random.state();
    machine.startup_random = startup_random;
    let named_group = group
        .as_ref()
        .map(|group| name_group(&machine.store, group));
    let is_symmetric = group.is_some();
    let is_live_dumped = settings.is_dumped && !ir.model.live_formula.is_empty();
    let canonicalizer = group.map(|group| {
        let order = ir.tlc_order.iter().map(|&index| index as usize).collect();
        Canonicalizer::new(&machine.store, group, order)
    });
    let width = context.width;
    let uses_random = ir.builtins.iter().any(|builtin| {
        matches!(
            &*ir.texts[builtin.name as usize],
            "RandomElement"
                | "RandomSubset"
                | "RandomSetOfSubsets"
                | "RandomSubsetSet"
                | "TestRandomSetOfSubsets"
        )
    });
    let uses_io = ir.builtins.iter().any(|builtin| {
        let name = &*ir.texts[builtin.name as usize];
        name.starts_with("Json") || name.starts_with("ndJson")
    });
    let spill = settings
        .spill
        .as_ref()
        .filter(|_| distributed.is_none() && shards.is_none());
    let releases_ids = !settings.is_fingerprint_verified
        && !model.is_recording_graph
        && !settings.is_dumped
        && !settings.is_dot_dumped
        && !is_debugged
        && !settings.is_debugged
        && !settings.is_continued
        && !settings.is_live_checked
        && !settings.handoff_on_stop
        && !is_picking
        && !is_printing_on
        && !is_ranking
        && !is_lambda_built
        && !is_tlc_cache_used
        && !is_compiled_cached
        && !is_count_read
        && !is_distinct_read
        && !is_trace_read
        && !reads_tuple_class
        && !program.reads_initial_phase
        && !ir.may_access_registers()
        && !uses_random
        && !uses_io
        && context.possible.is_empty()
        && context.next.is_some()
        && settings.checkpoint.is_none()
        && settings.stop_at.is_none()
        && settings.state_log.is_none()
        && settings.dfid.is_none()
        && settings.distributed.is_none()
        && settings.recover.is_none()
        && spill.is_none_or(|to| to.states.is_none())
        && settings.test_evaluations.is_none();
    let mut states = States::new(
        ir,
        &context,
        settings,
        is_symmetric,
        spill,
        uses_random,
        releases_ids,
    );
    let window = spill.map_or(usize::MAX, |to| {
        to.states
            .unwrap_or_else(|| {
                let row_bytes = (width + states.stored_key_width().unwrap_or(0)) * size_of::<Id>()
                    + usize::from(states.stores_fingerprints) * size_of::<u64>()
                    + size_of::<i32>()
                    + usize::from(states.releases_ids) * size_of::<u32>();
                crate::spill::SPILL_BYTES / row_bytes.max(1)
            })
            .max(1)
            .min(states.set.entry_budget())
    });
    if shards.is_some() && is_picking && !states.set.indexed() {
        states.set = Visited::new(true, settings.large_region_advice, None, None);
    }
    if settings.recover.is_none() {
        states.shards = shards.cloned();
    }
    let mut search = Search::new(
        states,
        reporter,
        is_distinct_read,
        is_pipelined,
        program.polynomial(),
    );
    search.is_continued = settings.is_continued;
    search.reports_debug_states = settings.is_debugged;
    search.is_dfid = settings.dfid.is_some();
    search.accounts_sharded_blocks = distributed_safety && shards.is_some();
    search.is_contest_tracked = settings.workers > 1;
    // Only the contest tracking keeps the states' indices for workers, until a level is shared.
    let is_index_read = settings.is_fingerprint_verified
        || model.is_recording_graph
        || settings.dfid.is_some()
        || settings.distributed.is_some()
        || shards.is_some();
    search.is_counted = is_count_read;
    if settings.is_dot_dumped {
        search.dot = Some(DotLog::default());
        search.is_dot_labelled = model.is_labelled && context.actions.is_some();
    }
    // TLC's trace of a state is the one its workers wrote (`TLCTrace`), found again from the
    // fingerprints of a VIEW or symmetry's representative, where the search keeps the states it
    // reached; the liveness checker evaluates its atoms off the search.
    search.is_trace_kept = is_trace_read
        && settings.workers == 1
        && settings.dfid.is_none()
        && !settings.is_continued
        && !model.is_recording_graph
        && !is_symmetric
        && context.view.is_none();
    search.is_print_race_tracked = settings.workers > 1 && settings.dfid.is_none();
    search.possible = vec![-1; context.possible.len()];
    search.canonicalizer = canonicalizer;
    search.is_lambda_built = is_lambda_built;
    search.is_picking = is_picking;
    search.held = (model.is_recording_graph && is_printing_on).then(Vec::new);
    search.graph = model.is_recording_graph.then(|| Graph {
        spill: settings.spill.clone(),
        ..Graph::for_search(
            &context,
            model.is_labelled,
            search.states.key_width.is_some(),
        )
    });
    let mut online = None;
    let mut online_declined: Option<String> = None;
    if settings.is_violation_reported && search.graph.is_some() && context.is_live_registered {
        let properties: Vec<Vec<Term>> = model
            .live_properties
            .iter()
            .map(|property| to_terms(&property.formula))
            .collect();
        let property_terms: Vec<&[Term]> = properties.iter().map(Vec::as_slice).collect();
        let checker = tla_live::Online::new_with_spill(
            &context.live,
            &property_terms,
            settings.spill.as_ref(),
        );
        let declined = match &checker {
            Err(declined) => Some(declined.0.as_str()),
            Ok(_) if search.states.key_width.is_some() || is_symmetric => {
                Some("TLC's registers in the atoms under SYMMETRY or a VIEW")
            }
            Ok(_) if context.diameter_atoms.contains(&true) => {
                Some("TLC's registers and TLCGet(\"diameter\") in the atoms")
            }
            Ok(_) => None,
        };
        if let Some(reason) = declined {
            return SearchOutcome::Declined(reason.into());
        }
        search.held = None;
        online = checker.ok();
    }
    let actions = context
        .actions
        .as_ref()
        .filter(|_| model.is_labelled && (model.is_recording_graph || settings.is_dot_dumped));
    let is_live_checked = settings.is_live_checked && actions.is_some();
    let mut out_degrees = [0u64; OUT_DEGREE_BUCKETS];
    let mut checkpoint_count = 0usize;
    let mut checkpoint_generated = 0u64;
    let mut checkpoint_possible = search.possible.clone();
    let mut initial_states = (0, 0);
    let mut dfid_initial_count = 0usize;
    let mut dfid_register_failure = None;
    let mut is_past_initial = false;
    let mut workers: Vec<Worker<'_>> = Vec::new();
    let mut pool: Option<Pool> = None;
    let graph_tables = |machine: &mut Machine<'_>,
                        search: &Search<'_, States>,
                        expanded: usize,
                        count: usize,
                        reals: Option<&Reals>,
                        last_diameter: Option<u32>,
                        asked: Option<&[bool]>|
     -> Result<Vec<Table>, &'static str> {
        let graph = search.graph.as_ref().expect("a graph");
        let edge_count = graph.edge_offsets[expanded] as usize;
        let is_enabled_exact = !machine.is_past_walk;
        let is_comparable = !machine.store.has_unordered_strings()
            && machine
                .assigned_shapes
                .as_ref()
                .is_some_and(|joins| joins.iter().all(ShapeJoin::is_comparable));
        let is_next_taken = is_enabled_exact
            && (graph.partial.is_none() || !is_warning)
            && !machine.is_membership_unsafe
            && is_comparable;
        let levels: Option<Vec<u32>> = context.level_atoms.contains(&true).then(|| {
            let mut levels: Vec<u32> = Vec::with_capacity(count);
            for &parent in search.states.parents.all(count).iter() {
                let level = parent_index(parent).map_or(1, |parent| levels[parent] + 1);
                levels.push(level);
            }
            levels
        });
        {
            let mut known = search
                .states
                .atom_answers
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            if known.is_empty() {
                *known = context
                    .repeatable_atoms
                    .iter()
                    .map(|&is_repeatable| is_repeatable.then(Vec::new))
                    .collect();
            }
        }
        let found;
        let live = match reals {
            Some(reals) => LiveGraph {
                states: &reals.states,
                width,
                count: reals.states.len() / width,
                expanded: reals.expanded(),
                edge_offsets: &reals.offsets,
                edges: &reals.edges,
                labels: reals.labels.as_deref(),
                is_enabled_exact,
                is_next_taken,
                partial: None,
                pieces: None,
                levels: None,
                known: None,
                is_distinct: false,
                asked,
            },
            None => {
                found = search.states.ids.all(count);
                LiveGraph {
                    states: &found,
                    width,
                    count,
                    expanded,
                    edge_offsets: &graph.edge_offsets[..=expanded],
                    edges: &graph.edges[..edge_count],
                    labels: graph.labels.as_ref().map(|labels| &labels[..edge_count]),
                    is_enabled_exact,
                    is_next_taken,
                    partial: graph.partial,
                    // The search may not reach a piece of an action from each state.
                    pieces: graph
                        .pieces
                        .as_ref()
                        .filter(|_| !machine.watching_atom_warnings)
                        .map(|pieces| {
                            (&pieces[..edge_count * graph.piece_width], graph.piece_width)
                        }),
                    levels: levels.as_deref(),
                    known: (!machine.collecting_atom_warnings)
                        .then_some(&search.states.atom_answers),
                    is_distinct: is_comparable && settings.dfid.is_none(),
                    asked,
                }
            }
        };
        // TLC's workers evaluate the atoms of each state they expand once they enqueued its new
        // successors (`Worker.doNextCheckLiveness`), as another worker expands one of those: what
        // the atoms print comes in an order that changes from run to run, but for a graph of the
        // one initial state, whose atoms TLC's main thread evaluates (`ModelChecker.doInit`).
        let outer = (machine.is_print_raced, machine.is_worker_evaluating);
        machine.is_print_raced = settings.workers > 1 && count > 1;
        machine.is_worker_evaluating = settings.workers > 1;
        let helpers = atom_threads.min(count);
        // TLC evaluates the atoms on a state's steps once it added every successor of the state
        // to its fingerprints (`Worker.doNextCheckLiveness`).
        machine.is_successor_seen = Some(true);
        // What the search printed and hasn't reported yet is none of the atoms' own.
        let printed = std::mem::take(&mut machine.output);
        let answered = answer_atoms(
            machine,
            &live,
            &context.atoms,
            settings.is_live_checked,
            context.is_live_printing,
            &Diameters {
                atoms: &context.diameter_atoms,
                last: last_diameter,
            },
            &mut (0..helpers)
                .filter(|_| helpers > 1 && !settings.is_live_checked && !context.is_live_printing)
                .map(|_| {
                    let mut helper = Machine::new(&program, Store::placeholder());
                    helper.is_successor_seen = Some(true);
                    helper
                })
                .collect::<Vec<_>>(),
        );
        machine.output.splice(0..0, printed);
        machine.is_successor_seen = None;
        (machine.is_print_raced, machine.is_worker_evaluating) = outer;
        answered
    };
    let mut threads_used = 1;
    // TLC checks the temporal properties part way through the search as well (ModelChecker's
    // doPeriodicWork), which the engine does where the checker takes the graph so far as TLC does:
    // without the states the search reached but didn't store, prints or TLC's diameter.
    let is_periodic = settings.is_liveness_periodic
        && model.is_recording_graph
        && online.is_none()
        && search.states.key_width.is_none()
        && search.held.is_none()
        && !context.is_live_printing
        && !settings.is_live_checked
        && !context.diameter_atoms.contains(&true);
    let mut periodic_size = 1usize;
    let mut periodic_time = Duration::ZERO;
    let mut test_live_check_at = settings.test_live_check_at.filter(|_| is_periodic);
    let is_graph_bounded = Cell::new(model.is_recording_graph && !is_periodic);
    // TLC stops at the first state whose tableau node accepts every behavior as it adds the states
    // to the behavior graphs (`LiveCheck#addNextState`), even under -lncheck final. The search looks
    // for one as its graph grows where looking has no effect the run would show, and else once it
    // ends.
    let mut accepts_at = (settings.is_violation_reported
        && model.is_recording_graph
        && online.is_none()
        && search.held.is_none()
        && search.states.key_width.is_none()
        && !is_symmetric
        && !is_printing
        && !is_warning
        && !is_ranking
        && !is_debugged
        && !is_tlc_cache_used
        && !uses_random
        && !context.is_live_printing
        && !context.is_live_search_read
        && !context.diameter_atoms.contains(&true)
        && !settings.is_live_checked
        && !settings.is_continued
        && !settings.is_dumped
        && !settings.is_dot_dumped
        && settings.state_log.is_none()
        && settings.dfid.is_none()
        && distributed.is_none()
        && tla_live::may_accept(&context.live))
    .then_some(FIRST_ACCEPTANCE_CHECK);
    let mut periodic_lasso: Option<(Vec<Table>, Liveness, usize)> = None;
    let mut checkpoint_declined: Option<&'static str> = None;
    let result = (|| -> Outcome<()> {
        let unassigned = vec![UNASSIGNED; width];
        machine.set_current(&unassigned, 0);
        machine.set_next(&unassigned);
        machine.reset_assigned();
        let zero = machine.store.int(0)?;
        machine.set_slot(LEVEL_SLOT, zero);
        if search.is_trace_kept {
            machine.set_slot(TRACE_SLOT, tla_values::store::EMPTY_TUPLE);
            machine.trace_epoch = Some(u64::MAX);
        }
        search.set_distinct(&mut machine, 0)?;
        search.set_counts(&mut machine, 0, 0, 1)?;
        if machine.registers.is_exit {
            return Err(Bail(EXIT_AT_STARTUP));
        }
        machine.is_pause_prompted =
            settings.dfid.is_none() && settings.workers == 1 && settings.is_violation_reported;
        search.reporter.initial_states_started();
        machine.assigned_shapes = context.assigned_shapes();
        machine.is_before_initial_state = true;
        machine.begin_evaluation();
        let generation = machine.begin_generation(true);
        if settings.dfid.is_some() {
            let result = search.dfid_init(&mut machine, &context, &mut dfid_initial_count);
            if result == Err(crate::dfid::NO_WORKER) {
                let state = search.violation.take().and_then(|found| found.last);
                if state.is_some() && machine.program.holds_collapsed() {
                    return Err(Bail("DFID initial failure has an unrenderable value"));
                }
                search.flush(&mut machine);
                machine.set_current(&unassigned, 0);
                machine.set_next(&unassigned);
                machine.reset_assigned();
                machine.set_slot(LEVEL_SLOT, zero);
                machine.is_before_initial_state = true;
                search.generated = 0;
                search.initial_generated = 0;
                dfid_initial_count = 0;
                let replay = search.dfid_init(&mut machine, &context, &mut dfid_initial_count);
                if let Err(bail) = replay
                    && bail != crate::dfid::NO_WORKER
                {
                    return Err(bail);
                }
                dfid_register_failure = Some((state, replay.is_err()));
            }
            result?;
        } else if distributed_safety {
            let mut stopped = None;
            let walk = (context.init)(&mut machine, &mut |machine: &mut Machine<'_>| {
                machine.is_before_initial_state = false;
                if stopped.is_some() {
                    return Err(Bail(
                        "another initial state after a distributed initial violation",
                    ));
                }
                let visit = search.visit_initial(machine, &context);
                if let Err(bail) = visit
                    && search.violation.as_ref().is_some_and(|found| {
                        matches!(
                            found.kind,
                            ViolationKind::InitialInvariant(_) | ViolationKind::InitialPredicate(_)
                        )
                    })
                {
                    // TLCServer's first functor keeps the error and lets Init finish.
                    stopped = Some(bail);
                    return Ok(());
                }
                visit
            });
            if let Some(bail) = stopped {
                let reason = if walk.is_err() {
                    Some("the rest of Init after a distributed initial violation")
                } else if search
                    .violation
                    .as_ref()
                    .is_some_and(|found| found.counts.distinct == search.states.count() as u64)
                {
                    Some("a distributed initial violation outside the model constraints")
                } else if machine.random.state() != startup_random {
                    Some(
                        "a distributed initial violation after a random draw in Init or its checks",
                    )
                } else {
                    None
                };
                if let Some(reason) = reason {
                    search.violation = None;
                    return Err(Bail(reason));
                }
                return Err(bail);
            }
            walk?;
            machine.is_before_initial_state = false;
        } else {
            if !search.walk_initial(&mut machine, &context, is_init_shared)? {
                if workers.is_empty() {
                    let pool = pool.insert(Pool::new(thread_count, NESTING_STACK_BYTES));
                    machine.limit_memo(memo_entries / thread_count);
                    workers = init::new_workers(
                        pool,
                        &program,
                        &machine,
                        search.canonicalizer.as_ref(),
                        memo_entries,
                    );
                }
                let pool = pool.as_ref().expect("the threads of the initial states");
                if search.share_initial(&mut machine, &mut workers, pool, &context)? {
                    threads_used = threads_used.max(thread_count);
                } else {
                    workers.clear();
                    search.walk_initial(&mut machine, &context, false)?;
                }
            }
            machine.is_before_initial_state = false;
        }
        search.flush(&mut machine);
        initial_states = (search.initial_generated, search.states.count() as u64);
        if let Some(debugger) = machine.debugger()
            && !search.debug_generated.is_empty()
        {
            debugger.generated(&machine.live(), None, &search.debug_generated);
        }
        drop(generation);
        // Where TLCSet("exit", TRUE) ran as TLC computed the initial states, it computes them all,
        // then its workers find the queue finished before they expand one (`ModelChecker.stop`).
        let is_exit_initial = machine.registers.is_exit;
        if is_exit_initial && machine.program.workers > 1 {
            return Err(Bail(EXIT_RACED));
        }
        // TLC adds each initial state to the behavior graphs as it finds it, and stops where an
        // atom fails to evaluate. It then replays the initial states with its call stack, checking
        // each again and adding those after the one it failed at, and stops again where an atom of
        // one of them fails. The engine follows that where every initial state it generated is
        // distinct, so a state's position is its count, and where it reported the progress TLC
        // did up to the failing state. The invariants and implied inits the replay checks again
        // held of every initial state, which the engine checked before.
        if settings.is_violation_reported
            && search.graph.is_some()
            && online.is_none()
            && search.states.key_width.is_none()
            && search.held.is_none()
            && !context.is_live_printing
            && !context.diameter_atoms.contains(&true)
        {
            let count = search.states.count();
            // TLC adds an initial state by testing the state predicates of the tableaux' initial
            // nodes, so only their atoms are answered.
            let asked = tla_live::initially_read(&context.live).map(|read| {
                let mut asked = vec![false; context.atoms.len()];
                for atom in read {
                    if let Some(is_asked) = asked.get_mut(atom as usize) {
                        *is_asked = true;
                    }
                }
                asked
            });
            let tables = graph_tables(
                &mut machine,
                &search,
                0,
                count,
                None,
                None,
                asked.as_deref(),
            )
            .map_err(Bail)?;
            if let Some(unanswered) = unanswered_at(
                &context.live,
                &search,
                &tables,
                context
                    .level_atoms
                    .contains(&true)
                    .then_some(&context.level_atoms[..]),
                0,
                count,
            ) {
                let failing = unanswered.state as u64 + 1;
                let is_followed = initial_states.0 == initial_states.1
                    && std::iter::successors(Some(2u64), |count| count.checked_mul(2))
                        .take_while(|&count| count < initial_states.0)
                        .all(|count| count < failing);
                let replayed = replayed_unanswered(
                    &context.live,
                    &search,
                    &tables,
                    context
                        .level_atoms
                        .contains(&true)
                        .then_some(&context.level_atoms[..]),
                    count,
                    unanswered.state as usize + 1,
                );
                // TLC's replay stops at the state whose atom fails, and reports its counts then.
                let replayed_count = replayed
                    .as_ref()
                    .map_or(initial_states.0, |replayed| replayed.state as u64 + 1);
                search.violation = is_followed.then(|| Found {
                    kind: ViolationKind::Error {
                        site: ErrorSite::InitialAtom {
                            atom: unanswered.atom,
                            replayed: replayed.as_ref().map(|replayed| replayed.atom),
                        },
                    },
                    parent: None,
                    last: Some(search.states.state(unanswered.state).into_owned()),
                    fingerprint: None,
                    random: None,
                    replayed: replayed
                        .map(|replayed| search.states.state(replayed.state).into_owned()),
                    counts: StopCounts {
                        generated: replayed_count,
                        distinct: replayed_count,
                        queued: replayed_count,
                        depth: 1,
                        ..StopCounts::default()
                    },
                });
                return Err(Bail(ATOM_FAILED));
            }
        }
        if search.held.is_none() {
            search
                .reporter
                .initial_states(initial_states.0, initial_states.1);
        }
        is_past_initial = true;
        if machine
            .debugger()
            .is_some_and(|debugger| debugger.is_terminated())
        {
            return Ok(());
        }
        if let Some(online) = &mut online {
            // TLC evaluates an atom of an initial state as it finds the state, among the initial
            // predicate's own evaluations, which the search doesn't follow.
            if online.asks_initial_states() && search.states.count() > 0 {
                return Err(Bail(ONLINE_INITIAL));
            }
            for state in 0..search.states.count() as u32 {
                add_online(
                    &mut machine,
                    &context,
                    &search,
                    online,
                    (state, true),
                    &mut online_declined,
                )?;
            }
        }
        if settings.dfid.is_some() && context.next.is_none() {
            search.expanding = search.states.count();
            return Ok(());
        }
        if context.next.is_none() && search.states.count() > 0 {
            search.violation = Some(Found {
                kind: ViolationKind::NoNextState,
                parent: None,
                last: None,
                fingerprint: None,
                random: None,
                replayed: None,
                counts: StopCounts::default(),
            });
            return Err(Bail(NO_NEXT_STATE));
        }

        if let Some(limit) = settings.dfid {
            if (is_printing && initial_states.0 > 1)
                || is_distinct_read
                || is_picking
                || model.is_recording_graph
                || (settings.is_continued && initial_states.0 > 1)
                || settings.is_dumped
                || settings.state_log.is_some()
                || !context.possible.is_empty()
            {
                return Err(Bail(
                    "DFID with effects, liveness, continuation, or output files",
                ));
            }
            let initial: Vec<(u64, (usize, Vec<Id>))> = search
                .states
                .fingerprints
                .all(search.states.count())
                .iter()
                .copied()
                .enumerate()
                .map(|(index, fingerprint)| {
                    (
                        fingerprint,
                        (index, search.states.state(index as u32).into_owned()),
                    )
                })
                .collect();
            let independent_initials = initial.len() > 1
                && !is_printing
                && !is_cached
                && !is_ranking
                && !is_lambda_built
                && !is_symmetric
                && context.view.is_none()
                && !settings.is_continued
                && context.action_properties.is_empty()
                && !ir.builtins.iter().any(|builtin| {
                    let name = &*ir.texts[builtin.name as usize];
                    builtin.flags & tla_ir::Builtin::EXTERNAL_CLASS != 0
                        || name.starts_with("Json")
                        || name.starts_with("ndJson")
                        || matches!(
                            name,
                            "TLCGet"
                                | "TLCSet"
                                | "TLCGetAndSet"
                                | "TLCGetOrDefault"
                                | "RandomElement"
                                | "RandomSubset"
                                | "RandomSetOfSubsets"
                                | "RandomSubsetSet"
                                | "TestRandomSetOfSubsets"
                        )
                });
            let mut statuses = crate::dfid::Statuses::new();
            for (fingerprint, _) in &initial {
                statuses.insert(*fingerprint);
            }
            let mut terminated = false;
            for limit_now in 2..=limit {
                if terminated {
                    search.expanding = search.states.count();
                    return Ok(());
                }
                machine.dfid_waiting_for_worker = false;
                machine.registers.clear_named();
                search.dfid_level = limit_now;
                search.reporter.dfid_level(
                    limit_now,
                    search.generated,
                    search.states.count() as u64,
                );
                if search.reporter.is_cancelled() {
                    return Err(Bail(CANCELLED));
                }
                let result = crate::dfid::run_level(
                    &mut statuses,
                    &initial,
                    limit_now,
                    independent_initials,
                    |path, depth, leaf, statuses| {
                        let ((index, state), prefix) = path.split_last().expect("DFID path");
                        search.states.parents.set(
                            *index,
                            prefix.last().map_or(-1, |(parent, _)| *parent as i32),
                        );
                        let index = *index;
                        search.expanding = index;
                        search.level = u64::from(depth);
                        search.current.clear();
                        search.current.extend_from_slice(state);
                        let fingerprint = search.states.fingerprints.get(index);
                        search.reporter.dfid_expanded(depth, fingerprint);
                        search.dfid_leaf = leaf;
                        search.dfid_statuses =
                            Some(std::mem::replace(statuses, crate::dfid::Statuses::new()));
                        let expanded = search.expand(
                            &mut machine,
                            &context,
                            Some(fingerprint),
                            context.actions.as_deref(),
                            false,
                            model.check_deadlock,
                        );
                        *statuses = search.dfid_statuses.take().expect("DFID statuses");
                        if independent_initials
                            && (expanded.is_err()
                                || depth != 1
                                || search.successors != 1
                                || search.dfid_successors.as_slice()
                                    != [(fingerprint, (index, state.clone()))])
                        {
                            search.violation = None;
                            return Err(Bail("DFID initial-state order can affect the search"));
                        }
                        if expanded
                            .as_ref()
                            .is_err_and(|bail| bail.0 == INCOMPLETE_SUCCESSOR)
                            && !is_printing
                            && !is_symmetric
                            && context.view.is_none()
                        {
                            return Err(Bail("a DFID incomplete successor"));
                        }
                        // An invariant or an action property TLC's `doNext` evaluates catches
                        // an `Exception`, which a StackOverflowError isn't: the recursion the
                        // engine stopped at its depth escapes to its catch of any `Throwable`,
                        // which reports `EC.SYSTEM_STACK_OVERFLOW` instead.
                        let is_too_deep = expanded
                            .as_ref()
                            .is_err_and(|bail| bail.0 == crate::machine::TOO_DEEP);
                        if expanded.is_err()
                            && !is_too_deep
                            && !is_printing
                            && !is_symmetric
                            && context.view.is_none()
                            && !settings.is_continued
                            && !is_cached
                            && model.alias.is_none()
                            && context
                                .actions
                                .as_ref()
                                .is_none_or(|actions| actions.len() == 1)
                            && search.dfid_batch_size == 1
                            && search
                                .violation
                                .as_ref()
                                .is_some_and(|found| found.fingerprint.is_some())
                            && matches!(
                                search.violation.as_ref().map(|v| &v.kind),
                                Some(ViolationKind::ActionProperty(_))
                            )
                        {
                            return Err(Bail("a DFID action evaluation failure"));
                        }
                        if expanded.is_err()
                            && !is_too_deep
                            && !is_printing
                            && !is_symmetric
                            && context.view.is_none()
                            && !settings.is_continued
                            && !is_cached
                            && model.alias.is_none()
                            && context
                                .actions
                                .as_ref()
                                .is_none_or(|actions| actions.len() == 1)
                            && context.action_properties.is_empty()
                            && search
                                .violation
                                .as_ref()
                                .is_some_and(|found| found.fingerprint.is_some())
                            && search.dfid_batch_size == 1
                            && matches!(
                                search.violation.as_ref().map(|v| &v.kind),
                                Some(ViolationKind::Error {
                                    site: ErrorSite::Invariant(_)
                                })
                            )
                        {
                            return Err(Bail("a DFID invariant evaluation failure"));
                        }
                        if expanded.is_err()
                            && !is_printing
                            && !is_symmetric
                            && context.view.is_none()
                            && !settings.is_continued
                            && !is_cached
                            && model.alias.is_none()
                            && context
                                .actions
                                .as_ref()
                                .is_none_or(|actions| actions.len() == 1)
                            && matches!(
                                search.violation.as_ref().map(|v| &v.kind),
                                Some(ViolationKind::Error {
                                    site: ErrorSite::Next
                                })
                            )
                        {
                            return Err(Bail("a DFID next-state failure"));
                        }
                        if expanded.is_err() {
                            let supported = !is_printing
                                && !is_symmetric
                                && context.view.is_none()
                                && matches!(
                                    search.violation.as_ref().map(|v| &v.kind),
                                    Some(
                                        ViolationKind::Invariant(_)
                                            | ViolationKind::Deadlock { .. }
                                            | ViolationKind::ActionProperty(_)
                                    )
                                );
                            if !supported {
                                search.violation = None;
                            }
                            return Err(Bail(if supported {
                                "a DFID violation"
                            } else {
                                "a DFID violation or evaluation error"
                            }));
                        }
                        if is_printing && search.successors > 1 {
                            return Err(Bail("DFID effects while generating several successors"));
                        }
                        search.flush(&mut machine);
                        Ok((
                            std::mem::take(&mut search.dfid_successors),
                            search.dfid_all_nonleaf,
                        ))
                    },
                );
                match result {
                    crate::dfid::LevelResult::Finished { more } => terminated = !more,
                    crate::dfid::LevelResult::Ambiguous => {
                        return Err(Bail("DFID worker chooses among multiple states"));
                    }
                    crate::dfid::LevelResult::Stopped(error) => return Err(error),
                }
            }
            return Err(Bail("DFID depth limit reached before reporting completion"));
        }

        let can_partition = is_shared
            && program.next_partition.is_some()
            && !settings.is_fingerprint_verified
            && !is_cached
            && !is_count_read
            && settings.test_evaluations.is_none();
        let mut level_end = 0;
        search.level = 0;
        let mut level_start = (0, Instant::now(), 1);
        let mut sample_at = None;
        let started_at = Instant::now();
        let mut progress_at = started_at + settings.progress_interval.unwrap_or(FIRST_PROGRESS);
        let mut live_at = started_at + FIRST_PROGRESS;
        // TLC's check of the temporal properties on the graph of the states expanded so far, where
        // it grew enough and the checks took little enough of the time: it skips the nodes of the
        // states not yet expanded, and the search stops where it finds a counterexample.
        let mut check_periodically =
            |machine: &mut Machine<'_>, search: &mut Search<'_, States>| -> Outcome<()> {
                let expanded = search
                    .graph
                    .as_ref()
                    .map_or(0, |graph| graph.edge_offsets.len() - 1);
                let at = Instant::now();
                if test_live_check_at.is_some_and(|state| expanded >= state) {
                    test_live_check_at = None;
                } else if at < live_at {
                    return Ok(());
                }
                live_at = at + PROGRESS_INTERVAL;
                let count = search.states.count();
                let growth = expanded.saturating_sub(periodic_size) as f64 / periodic_size as f64;
                let budget = (at - started_at).as_secs_f64() * LIVENESS_RATIO;
                if expanded == count
                    || growth <= LIVENESS_GROWTH
                    || periodic_time.as_secs_f64() > budget
                {
                    return Ok(());
                }
                periodic_size = expanded;
                let tables = graph_tables(machine, search, expanded, count, None, None, None)
                    .map_err(Bail)?;
                let (liveness, size) =
                    check_liveness(model, search, &tables, None, false, &context, thread_count);
                periodic_time += at.elapsed();
                let (Some(branches), Verdict::Holds | Verdict::Lasso { .. }) =
                    (liveness.branches, &liveness.verdict)
                else {
                    is_graph_bounded.set(true);
                    return Ok(());
                };
                search.reporter.liveness_started(
                    branches as u64,
                    expanded as u64,
                    size,
                    [search.generated, count as u64, search.depth.max(1)],
                );
                if liveness.verdict == Verdict::Holds {
                    search.reporter.liveness_finished();
                    return Ok(());
                }
                periodic_lasso = Some((tables, liveness, expanded));
                Err(Bail(PERIODIC_LASSO))
            };
        let mut check_acceptance =
            |machine: &mut Machine<'_>, search: &Search<'_, States>| -> Outcome<()> {
                let expanded = search.expanding;
                if accepts_at.is_none_or(|states| expanded < states) {
                    return Ok(());
                }
                accepts_at = Some(expanded.saturating_mul(ACCEPTANCE_CHECK_GROWTH));
                let count = search.states.count();
                let tables = graph_tables(machine, search, expanded, count, None, None, None)
                    .map_err(Bail)?;
                match accepted_at(model, &context, search, &tables, expanded, count) {
                    Some(Some(Verdict::Accepted { .. })) => Err(Bail(ACCEPTED_EARLY)),
                    _ => Ok(()),
                }
            };
        search.expanding = 0;
        if is_exit_initial {
            if search.graph.is_some() || online.is_some() {
                return Err(Bail(
                    "unsupported: TLCSet(\"exit\", TRUE) with temporal properties",
                ));
            }
            return Ok(());
        }
        if (settings.checkpoint.is_some() || settings.recover.is_some())
            && let Some(reason) = checkpoint_unsupported(&machine, &search, settings)
        {
            checkpoint_declined = Some(reason);
            return Err(Bail(reason));
        }
        if let Some(directory) = &settings.recover {
            let restored = restore_checkpoint(
                &mut machine,
                &mut search,
                directory,
                model_id,
                &mut out_degrees,
            );
            if let Err(Bail(reason)) = restored {
                checkpoint_declined = Some(reason);
                return Err(Bail(reason));
            }
            if let Some(shards) = shards {
                let name = crate::checkpoint::shard_name(directory, model_id)
                    .map_err(|_| remote::BAD_SHARD)?;
                shards
                    .recover_shards(&name, &(&search.states.fingerprints, search.states.count()))
                    .map_err(|_| remote::BAD_SHARD)?;
                search.states.shards = Some(shards.clone());
                if !search.states.set.indexed() {
                    search.states.set =
                        visited::Visited::new(false, settings.large_region_advice, None, None);
                }
            }
            level_end = search.expanding;
            let count = search.states.count();
            search.recovered_initial = Some(count as u64);
            search.set_distinct(&mut machine, count)?;
        }
        // TLCApp applies -terse only on the server. A worker separately computes its
        // constants before evaluating successors and checking their invariants.
        let _worker_values = if distributed_safety
            && settings.terse_printer.is_some()
            && (is_ranking || is_printing)
            && search.expanding < search.states.count()
        {
            let entered =
                tla_values::written::current().map(|journal| journal.enter_expanding_values());
            if has_adopted_constants || !program.delegated.is_empty() {
                return Err(DISTRIBUTED_WORKER_STARTUP);
            }
            machine = Machine::new(&program, std::mem::take(&mut machine.store));
            machine.limit_memo(memo_entries);
            let group = start(&mut machine, &context, settings, &mut Quiet, None)
                .map_err(|_| DISTRIBUTED_WORKER_STARTUP)?;
            if machine.declined_worker_print {
                return Err(DISTRIBUTED_WORKER_PRINT);
            }
            if group
                .as_ref()
                .map(|group| name_group(&machine.store, group))
                != named_group
            {
                return Err(DISTRIBUTED_WORKER_STARTUP);
            }
            machine.startup_random = machine.random.state();
            entered
        } else {
            None
        };
        let mut waiting = settings
            .distributed
            .as_ref()
            .filter(|_| settings.checkpoint.is_some());
        let report_interval = settings.progress_interval.unwrap_or(PROGRESS_INTERVAL);
        let mut last_checkpoint = Instant::now();
        while waiting.is_some() || search.expanding < search.states.count() {
            let expanding = search.expanding;
            if let Some(server) = waiting {
                if search.reporter.is_cancelled() {
                    return Err(Bail(CANCELLED));
                }
                if server
                    .wait_for_worker_until(report_interval)
                    .map_err(|_| remote::REGISTRATION_FAILED)?
                {
                    waiting = None;
                    if expanding == search.states.count() {
                        break;
                    }
                }
            }
            if expanding == level_end
                && (expanding > 0 || waiting.is_some())
                && let Some(to) = &settings.checkpoint
                && to.due(
                    last_checkpoint.elapsed(),
                    settings.distributed.as_ref().map(|_| report_interval),
                )
            {
                if let Some(reason) = checkpoint_unsupported(&machine, &search, settings) {
                    checkpoint_declined = Some(reason);
                    return Err(Bail(reason));
                }
                search.reporter.checkpoint_started();
                if save_checkpoint(
                    &machine,
                    &search,
                    &out_degrees,
                    initial_states.1,
                    model_id,
                    to,
                    settings.distributed.as_deref(),
                )
                .is_err()
                {
                    const UNWRITTEN: &str = "unsupported: -checkpoint into a file it can't write";
                    checkpoint_declined = Some(UNWRITTEN);
                    return Err(Bail(UNWRITTEN));
                }
                search.reporter.checkpoint_finished();
                last_checkpoint = Instant::now();
            }
            if waiting.is_some() {
                let count = search.states.count();
                search.reporter.progress(
                    search.generated,
                    count as u64,
                    (count - expanding) as u64,
                    search.depth.max(1),
                );
                progress_at = Instant::now() + report_interval;
                continue;
            }
            let starts_level = expanding == level_end;
            if starts_level {
                search.level += 1;
                search.level_first = expanding;
                level_end = search.states.count();
                if search.states.releases_ids {
                    search.states.ids.release_before(expanding);
                }
                if search.states.releases_fingerprints {
                    search.states.fingerprints.release_before(expanding);
                }
            }
            if starts_level || sample_at == Some(expanding) {
                let states = level_end - expanding;
                let (previous_start, previous_at, previous_threads) = level_start;
                let per_state = (expanding > previous_start).then(|| {
                    previous_at.elapsed() * previous_threads / (expanding - previous_start) as u32
                });
                let work = per_state.map_or(Duration::ZERO, |per_state| per_state * states as u32);
                let choices = if can_partition && per_state.is_none() && states < thread_count {
                    states.saturating_mul(context.actions.as_ref().map_or(1, Vec::len))
                } else {
                    states
                };
                let by_count = if choices >= settings.minimum_shared_level {
                    choices / settings.minimum_shared_level.div_ceil(2).max(1)
                } else {
                    1
                };
                let by_work = if work >= SHARED_WORK {
                    (work.as_nanos() / THREAD_WORK.as_nanos()) as usize
                } else {
                    1
                };
                let remote = distributed
                    .filter(|_| shards.is_some() || states >= settings.minimum_shared_level)
                    .map(|coordinator| (coordinator, coordinator.worker_count()))
                    .filter(|(_, workers)| *workers > 0);
                let requested = if can_partition && settings.minimum_shared_level <= 1 {
                    thread_count
                } else {
                    thread_count.min(by_count.max(by_work))
                };
                let partitions = if can_partition && requested > 1 && states < requested * 2 {
                    context
                        .next
                        .as_ref()
                        .and_then(|next| {
                            program.next_partitions(next, (requested * 2).div_ceil(states))
                        })
                        .unwrap_or_default()
                } else {
                    Vec::new()
                };
                let threads = requested.min(states.saturating_mul(partitions.len().max(1)));
                let is_shared = is_shared && !search.is_class_raced;
                sample_at = (remote.is_none()
                    && is_shared
                    && per_state.is_none()
                    && threads == 1
                    && (states > 2 || can_partition && states == 2))
                    .then_some(expanding + 1);
                if starts_level || remote.is_some() || threads > 1 {
                    level_start = (
                        expanding,
                        Instant::now(),
                        if is_shared { threads.max(1) as u32 } else { 1 },
                    );
                }
                if remote.is_some() || is_shared && threads > 1 {
                    debug_assert!(online.is_none() && search.held.is_none());
                    threads_used = threads_used.max(threads);
                    if remote.is_none() && workers.is_empty() {
                        let pool = pool
                            .get_or_insert_with(|| Pool::new(thread_count, NESTING_STACK_BYTES));
                        machine.limit_memo(memo_entries / thread_count);
                        workers = init::new_workers(
                            pool,
                            &program,
                            &machine,
                            search.canonicalizer.as_ref(),
                            memo_entries,
                        );
                    }
                    // Keep exact parents on narrow local levels even if the timing heuristic
                    // shared them. A wide or remote level can leave a trace's parents unknown.
                    if search.level_first + 1 != level_end
                        && (search.contested.is_none()
                            || remote.is_some()
                            || level_end - search.level_first >= MINIMUM_SHARED_LEVEL)
                    {
                        search.contested = None;
                        if !is_index_read {
                            search.states.set.forget_indices();
                        }
                    }
                    let end = level_end.min(expanding.saturating_add(window));
                    let level = Level {
                        completed_parts: if partitions.is_empty() {
                            Vec::new()
                        } else {
                            (expanding..end).map(|_| AtomicUsize::new(0)).collect()
                        },
                        partitions,
                        candidate_budget: window.div_ceil(threads),
                        start: expanding,
                        end,
                        threads,
                        number: search.level,
                        cursor: Padded(AtomicUsize::new(expanding)),
                        stop: Padded(AtomicUsize::new(
                            settings
                                .stop_at
                                .filter(|&at| at >= expanding)
                                .map_or(end, |at| at.min(end)),
                        )),
                        is_pipelined,
                        is_live_checked,
                        check_deadlock: model.check_deadlock,
                        is_graph_bounded: is_graph_bounded.get(),
                        stop_at: settings.stop_at,
                        test_progress_at: settings.test_progress_at,
                        progress_interval: settings.progress_interval.unwrap_or(PROGRESS_INTERVAL),
                        is_class_read: program.reads_tuple_class,
                    };
                    let expanded = search.expand_level(
                        &mut machine,
                        &mut workers,
                        match remote {
                            Some((coordinator, peers)) => Expansion::Remote(coordinator, peers),
                            None => {
                                Expansion::Threads(pool.as_ref().expect("the threads of the level"))
                            }
                        },
                        &context,
                        &level,
                        actions.map(Vec::as_slice),
                        &mut out_degrees,
                        (!is_periodic).then_some(&mut progress_at),
                    );
                    checkpoint_count = search.states.count();
                    checkpoint_generated = search.generated;
                    expanded?;
                    if end < level_end {
                        sample_at = Some(search.expanding + usize::from(search.expanding < end));
                    }
                    if program.is_evaluation_budget_spent() {
                        return Err(Bail(EVALUATIONS_SPENT));
                    }
                    if search.reporter.is_cancelled() {
                        return Err(Bail(CANCELLED));
                    }
                    check_acceptance(&mut machine, &search)?;
                    if is_periodic {
                        check_periodically(&mut machine, &mut search)?;
                    }
                    if Instant::now() >= progress_at {
                        progress_at = Instant::now()
                            + settings.progress_interval.unwrap_or(PROGRESS_INTERVAL);
                        let count = search.states.count() as u64;
                        search.reporter.progress(
                            search.generated,
                            count,
                            count - search.expanding as u64,
                            search.depth.max(1),
                        );
                    }
                    continue;
                }
            }
            checkpoint_count = search.states.count();
            checkpoint_generated = search.generated;
            checkpoint_possible.clone_from(&search.possible);
            if Some(expanding) == settings.stop_at {
                return Err(Bail("stopped where TLA_NEXT_STOP_AT asked"));
            }
            check_acceptance(&mut machine, &search)?;
            if is_graph_bounded.get() && search.states.count() > MAXIMUM_GRAPH_STATES {
                return Err(Bail(GRAPH_TOO_LARGE));
            }
            if search.graph.as_ref().is_some_and(|graph| {
                search.states.count() >= i32::MAX as usize || graph.edges.len() >= i32::MAX as usize
            }) {
                return Err(Bail(GRAPH_TOO_LARGE));
            }
            search.states.ids.expand(expanding, &mut search.current);
            let fingerprint = search
                .states
                .stores_fingerprints
                .then(|| search.states.fingerprints.get(expanding));
            search.probes_block_first = search.accounts_sharded_blocks
                && search.graph.is_none()
                && search.states.replayed_block.is_none()
                && search.states.key_width.is_none()
                && actions.is_none()
                && !is_debugged
                && !is_count_read
                && !is_distinct_read
                && !is_picking;
            let output_before = machine.output.len();
            let cache_before = search.accounts_sharded_blocks.then(|| {
                let cache = search
                    .states
                    .local_cache
                    .get_or_insert_with(|| Box::new(remote::Cache::new()));
                cache.begin_block();
                cache.counts()
            });
            let expanded = search.expand(
                &mut machine,
                &context,
                fingerprint,
                actions.map(Vec::as_slice),
                is_live_checked,
                model.check_deadlock,
            );
            if let Some(shards) = shards {
                if search.accounts_sharded_blocks
                    && search.states.replayed_block.is_none()
                    && machine
                        .output
                        .iter()
                        .skip(output_before)
                        .any(|event| matches!(event, Printed::Values(_)))
                {
                    return Err(remote::SCALAR_WORKER_PRINT);
                }
                if expanded.is_ok() {
                    search.states.commit_parent(shards)?;
                }
            }
            if let (Some(shards), Some((before_hits, before_misses))) = (shards, cache_before) {
                if expanded.is_err()
                    && search.states.replayed_block.is_none()
                    && !search.probes_block_first
                    && !search
                        .violation
                        .as_ref()
                        .is_some_and(|found| matches!(found.kind, ViolationKind::Deadlock { .. }))
                {
                    return Err(remote::INCOMPLETE_BLOCK);
                }
                let cache = search.states.local_cache.as_ref().unwrap();
                let added = if expanded.is_ok() {
                    search
                        .states
                        .fingerprints
                        .range(checkpoint_count..search.states.count())
                } else {
                    Cow::Borrowed(&[][..])
                };
                let queries = if let Some((worker, queries)) = search.states.replayed_block.take() {
                    shards.received(worker, &added);
                    queries
                } else {
                    let (hits, misses) = cache.counts();
                    shards.local_worker_statistics(
                        hits - before_hits,
                        misses - before_misses,
                        &added,
                    );
                    cache.queries()
                };
                shards.count_block(queries, expanded.is_ok().then_some(search.successors));
            }
            // What TLC evaluates once its workers ended, on its main thread, prints in order.
            machine.is_print_raced = false;
            machine.is_worker_evaluating = false;
            if let Err(bail) = expanded {
                if distributed_safety && let Some(found) = &mut search.violation {
                    // A failed singleton block contributes neither successors nor an FP-set put.
                    let admitted = search.states.parents.len() as u64 - search.new_states;
                    let completed = expanding as u64;
                    found.counts.generated =
                        search.generated - search.initial_generated - search.successors + admitted
                            - completed;
                    found.counts.distinct = admitted;
                    found.counts.queued = admitted - completed - 1;
                    found.counts.depth = search.level + u64::from(admitted > level_end as u64);
                }
                if let Some(Found {
                    kind:
                        ViolationKind::Error {
                            site: ErrorSite::Invariant(_),
                        },
                    counts,
                    ..
                }) = &mut search.violation
                {
                    for (count, completed) in counts.out_degrees.iter_mut().zip(out_degrees) {
                        *count += completed;
                    }
                }
                return Err(bail);
            }
            if let Some(graph) = &mut search.graph {
                graph.successor_counts.push(search.successors as u32);
                graph.new_counts.push(search.new_states as u32);
                graph.edge_offsets.push(graph.edges.len() as u32);
                graph.diameters.push(search.depth.max(1) as u32);
                graph.possible.extend_from_slice(&search.possible);
            }
            out_degrees[(search.new_states as usize).min(OUT_DEGREE_BUCKETS - 1)] += 1;
            if search.chain_expansions == expanding
                && search.successors == 1
                && search.new_states == 1
            {
                search.chain_expansions += 1;
            }
            search.flush(&mut machine);
            search.check_exit_followed(&machine)?;
            if let Some(online) = &mut online {
                add_online(
                    &mut machine,
                    &context,
                    &search,
                    online,
                    (expanding as u32, false),
                    &mut online_declined,
                )?;
                search.flush(&mut machine);
            }
            if is_periodic && (expanding & 0xff == 0 || settings.test_live_check_at.is_some()) {
                check_periodically(&mut machine, &mut search)?;
            }
            if machine
                .debugger()
                .is_some_and(|debugger| debugger.is_terminated())
            {
                search.expanding += 1;
                return Ok(());
            }
            if expanding & 0xff == 0 && search.reporter.is_cancelled() {
                return Err(Bail(CANCELLED));
            }
            if expanding & 0xff == 0 && Instant::now() >= progress_at {
                progress_at =
                    Instant::now() + settings.progress_interval.unwrap_or(PROGRESS_INTERVAL);
                let count = search.states.count() as u64;
                search.reporter.progress(
                    search.generated,
                    count,
                    count - expanding as u64 - 1,
                    search.depth.max(1),
                );
            }
            search.expanding += 1;
            if search.states.releases_ids && search.states.ids.is_chunk_start(search.expanding) {
                search.states.ids.release_before(search.expanding);
            }
            if search.states.releases_fingerprints
                && search.states.fingerprints.is_chunk_start(search.expanding)
            {
                search.states.fingerprints.release_before(search.expanding);
            }
            // TLC's worker finishes the state, then finds the queue finished (`stop`).
            if search.is_exit_followed {
                if search.graph.is_some() || online.is_some() {
                    return Err(Bail(
                        "unsupported: TLCSet(\"exit\", TRUE) with temporal properties",
                    ));
                }
                break;
            }
        }
        Ok(())
    })();
    let result = if machine
        .debugger()
        .is_some_and(|debugger| debugger.is_terminated())
    {
        online = None;
        search.graph = None;
        if let Some(held) = search.held.take() {
            for (index, events) in held.iter().enumerate() {
                for printed in events {
                    report_printed(search.reporter, &machine.store, printed);
                }
                if index == 0 {
                    search
                        .reporter
                        .initial_states(initial_states.0, initial_states.1);
                }
            }
            search.flush(&mut machine);
        }
        Ok(())
    } else {
        result
    };
    machine.disable_debugger();
    let variables: Vec<&str> = ir
        .variables
        .iter()
        .map(|&text| &*ir.texts[text as usize])
        .collect();
    let collisions = search.states.collisions;
    let graph_checkpoint = |machine: &mut Machine<'_>,
                            search: &Search<'_, States>,
                            expanded: usize,
                            count: usize,
                            expanding: usize,
                            tables: Vec<Table>,
                            possible: Vec<i64>|
     -> Checkpoint {
        let graph = search.graph.as_ref().expect("a graph");
        let states = &search.states;
        let edge_count = graph.edge_offsets[expanded] as usize;
        let tables = tables
            .into_iter()
            .enumerate()
            .map(|(position, table)| {
                if context.level_atoms.get(position) != Some(&true) {
                    return table;
                }
                Table {
                    answers: Vec::new(),
                    is_from_steps: false,
                    unknown: Some("TLCGet(\"level\") at the step that reached a state".into()),
                    prints: table.prints,
                }
            })
            .collect();
        Checkpoint {
            expanding: expanding as u64,
            count: count as u64,
            generated: search.initial_generated,
            initial_generated: search.initial_generated,
            out_degrees: [0; OUT_DEGREE_BUCKETS],
            states: share_states(&machine.store, &states.ids, count),
            parents: states.parents.all(count).into_owned(),
            keys: None,
            graph: Some(GraphCheckpoint {
                expanded: expanded as u64,
                successor_counts: graph.successor_counts[..expanded].to_vec(),
                new_counts: graph.new_counts[..expanded].to_vec(),
                edge_offsets: graph.edge_offsets[..=expanded].to_vec(),
                edges: graph.edges[..edge_count].to_vec(),
                labels: graph
                    .labels
                    .as_ref()
                    .map(|labels| labels[..edge_count].to_vec()),
                initial_counts: graph.initial_counts.clone(),
                is_enabled_exact: !machine.is_past_walk,
                tables,
            }),
            possible,
            startup: share_startup(machine, &context).ok(),
            startup_random,
            symmetry: named_group.clone(),
        }
    };
    if let Err(visited::DISK_FAILURE) = result {
        return SearchOutcome::Declined(visited::DISK_FAILURE.0.into());
    }
    if let Some((state, replay_failed)) = dfid_register_failure {
        return SearchOutcome::DfidInitialRegisterFailure {
            state,
            store: Box::new(machine.store),
            replay_output: machine.output,
            replay_failed,
            generated: dfid_initial_count as u64,
            distinct: search.states.count() as u64,
        };
    }
    if machine.declined_worker_print {
        return SearchOutcome::Declined(DISTRIBUTED_WORKER_PRINT.0.into());
    }
    if let Err(DISTRIBUTED_WORKER_STARTUP) = result {
        return SearchOutcome::Declined(DISTRIBUTED_WORKER_STARTUP.0.into());
    }
    if let Some(reason) = checkpoint_declined {
        return SearchOutcome::Declined(reason.into());
    }
    if settings.distributed.is_some()
        && let Err(
            reason @ (remote::BAD_REPLY
            | remote::BAD_SHARD
            | remote::REGISTRATION_FAILED
            | remote::INCOMPLETE_BLOCK
            | remote::SCALAR_WORKER_PRINT
            | tla_values::transfer::UNENCODABLE),
        ) = result
    {
        return SearchOutcome::Declined(reason.0.into());
    }
    // Whether the search ends with what checking its whole graph found.
    let mut is_graph_reported = false;
    let outcome = match result {
        Err(_)
            if settings.dfid.is_some()
                && !is_past_initial
                && dfid_initial_count == 1
                && !is_printing
                && !is_cached
                && !is_distinct_read
                && !is_symmetric
                && context.view.is_none()
                && model.alias.is_none()
                && !model.is_recording_graph
                && model.postconditions.is_empty()
                && context.possible.is_empty()
                && !settings.is_dumped
                && settings.state_log.is_none()
                && !settings.is_continued
                && search.violation.as_ref().is_some_and(|found| {
                    matches!(
                        found.kind,
                        ViolationKind::Error {
                            site: ErrorSite::InitialInvariant(_)
                        }
                    ) && found.counts.generated == 1
                        && found.counts.distinct == 1
                }) =>
        {
            let found = search
                .violation
                .take()
                .expect("DFID initial invariant failure");
            match to_violation(found, &mut machine, &context, &mut search, true) {
                Some(violation) => SearchOutcome::DfidInitialInvariantFailure(violation),
                None => SearchOutcome::Declined("DFID initial invariant failure state".into()),
            }
        }
        Err(bail) if bail.0 == "a DFID action evaluation failure" => {
            let mut found = search.violation.take().expect("DFID action failure");
            found.counts.is_dfid_replayed =
                settings.dfid.is_some_and(|max| search.dfid_level < max);
            if found.counts.is_dfid_replayed {
                found.counts.generated += 1;
            }
            match to_violation(found, &mut machine, &context, &mut search, true) {
                Some(violation) => SearchOutcome::DfidActionFailure(violation),
                None => SearchOutcome::Declined("DFID action failure trace".into()),
            }
        }
        Err(bail)
            if settings.dfid.is_some()
                && !is_past_initial
                && bail.0 == "an initial state that isn't complete"
                && !is_printing
                && !is_distinct_read =>
        {
            SearchOutcome::DfidInitialIncomplete {
                state: machine.current().to_vec(),
                holds_collapsed: machine.program.holds_collapsed(),
                store: Box::new(std::mem::replace(&mut machine.store, Store::new())),
            }
        }
        Err(bail) if bail.0 == "a DFID invariant evaluation failure" => {
            let mut found = search.violation.take().expect("DFID invariant failure");
            found.counts.is_dfid_replayed =
                settings.dfid.is_some_and(|max| search.dfid_level < max);
            if found.counts.is_dfid_replayed {
                found.counts.generated += 1;
            }
            match to_violation(found, &mut machine, &context, &mut search, true) {
                Some(violation) => SearchOutcome::DfidInvariantFailure(violation),
                None => SearchOutcome::Declined("DFID invariant failure trace".into()),
            }
        }
        Err(bail) if bail.0 == "a DFID next-state failure" => {
            let mut found = search.violation.take().expect("DFID failure");
            found.counts.is_dfid_replayed =
                settings.dfid.is_some_and(|max| search.dfid_level < max);
            match to_violation(found, &mut machine, &context, &mut search, true) {
                Some(violation) => SearchOutcome::DfidNextFailure(violation),
                None => SearchOutcome::Declined("DFID next-state failure trace".into()),
            }
        }
        Err(bail) if bail.0 == "a DFID incomplete successor" => {
            let mut states = search.states.path(search.expanding);
            states.push(search.successor.clone());
            SearchOutcome::DfidIncomplete {
                states,
                store: Box::new(std::mem::replace(&mut machine.store, Store::new())),
                action: search.action,
                holds_collapsed: machine.program.holds_collapsed(),
                generated: search.generated,
                distinct: search.states.count() as u64,
            }
        }
        Err(bail) if bail.0 == "a DFID violation" => {
            let found = search.violation.take().expect("DFID violation");
            match to_violation(found, &mut machine, &context, &mut search, true) {
                Some(violation) => SearchOutcome::DfidViolation(violation),
                None => SearchOutcome::Declined("DFID violation trace".into()),
            }
        }
        Err(bail) if bail.0 == "DFID depth limit reached before reporting completion" => {
            SearchOutcome::DfidLimited {
                generated: search.generated,
                distinct: search.states.count() as u64,
            }
        }
        Err(bail)
            if settings.dfid.is_some()
                && !is_past_initial
                && !is_printing
                && !is_distinct_read
                && !settings.is_continued
                && is_noted_failure(bail.0)
                && search.violation.is_none() =>
        {
            let found = Found {
                kind: ViolationKind::Error {
                    site: ErrorSite::Init,
                },
                parent: None,
                last: None,
                fingerprint: None,
                random: None,
                replayed: None,
                counts: StopCounts::default(),
            };
            match to_violation(found, &mut machine, &context, &mut search, true) {
                Some(violation) => SearchOutcome::DfidInitialFailure(violation),
                None => SearchOutcome::Declined(format!("DFID initial state failure: {}", bail.0)),
            }
        }
        Err(bail) if settings.dfid.is_some() && !is_past_initial && is_printing => {
            SearchOutcome::Declined(format!("DFID initial failure with printing: {}", bail.0))
        }
        Err(bail)
            if settings.dfid.is_some()
                && !is_past_initial
                && !matches!(
                    search.violation.as_ref().map(|found| &found.kind),
                    Some(ViolationKind::InitialInvariant(_) | ViolationKind::InitialPredicate(_))
                ) =>
        {
            SearchOutcome::Declined(format!("DFID initial state failure: {}", bail.0))
        }
        Err(bail) if bail.0 == OTHER_STEPS => SearchOutcome::Invariant(OTHER_STEPS.into()),
        Err(bail) if bail.0 == CANCELLED => SearchOutcome::Declined(CANCELLED.into()),
        Err(bail) if bail.0 == PERIODIC_LASSO => {
            let (tables, liveness, expanded) = periodic_lasso
                .take()
                .expect("the counterexample a check found");
            let count = search.states.count();
            if let Some(path) = &settings.state_log {
                write_state_log(
                    path,
                    &variables,
                    &search.states,
                    &machine.store,
                    &Logged {
                        count,
                        stopped: Some(PERIODIC_LASSO),
                        expanding: expanded,
                        graph: search.graph.as_ref(),
                    },
                );
            }
            if settings.is_dumped {
                let recovered = search.recovered();
                dump(
                    &machine,
                    search.reporter,
                    (
                        &search.states.ids.range(recovered..count),
                        &search.states.parents.range(recovered..count),
                    ),
                    width,
                    recovered,
                    is_live_dumped.then_some(expanded),
                );
            }
            let lasso_actions = match &liveness.verdict {
                Verdict::Lasso {
                    path, loop_start, ..
                } => label_lasso(&mut machine, &context, &mut search, path, *loop_start)
                    .unwrap_or_default(),
                _ => Vec::new(),
            };
            is_graph_reported = true;
            let checkpoint = settings.handoff_on_stop.then(|| {
                Box::new(graph_checkpoint(
                    &mut machine,
                    &search,
                    expanded,
                    count,
                    0,
                    tables,
                    search.possible.clone(),
                ))
            });
            let counts = Counts {
                generated: search.generated,
                distinct: count as u64,
                queued: (count - expanded) as u64,
                depth: search.depth.max(1),
                initial_generated: initial_states.0,
                initial_distinct: initial_states.1,
                out_degrees,
            };
            let violation = match &liveness.verdict {
                Verdict::Lasso {
                    path, loop_start, ..
                } if settings.is_violation_reported => to_lasso(
                    &mut machine,
                    &context,
                    &search,
                    (path, *loop_start),
                    &lasso_actions,
                    Vec::new(),
                    &counts,
                ),
                _ => None,
            };
            SearchOutcome::Complete {
                counts: Box::new(counts),
                checkpoint,
                liveness: Some(liveness),
                lasso_actions,
                violation,
                value_count: machine.store.value_count(),
                threads: threads_used,
                collisions,
                possible: search.possible.clone(),
                registers: None,
                fingerprints: search.states.into_fingerprints(),
            }
        }
        Ok(()) => {
            let count = search.states.count();
            if let Some(path) = &settings.state_log {
                write_state_log(
                    path,
                    &variables,
                    &search.states,
                    &machine.store,
                    &Logged {
                        count,
                        stopped: None,
                        expanding: count,
                        graph: search.graph.as_ref(),
                    },
                );
            }
            // TLC emits no stuttering steps past the first liveness error found by the graph check.
            let is_dump_deferred = is_live_dumped && search.graph.is_some() && online.is_none();
            let dump_to = |machine: &Machine<'_>,
                           search: &mut Search<'_, States>,
                           stuttered: Option<usize>| {
                let stuttered = stuttered.unwrap_or(search.expanding);
                let recovered = search.recovered();
                dump(
                    machine,
                    search.reporter,
                    (
                        &search.states.ids.range(recovered..count),
                        &search.states.parents.range(recovered..count),
                    ),
                    width,
                    recovered,
                    is_live_dumped.then_some(stuttered),
                );
            };
            if settings.is_dumped && !is_dump_deferred {
                dump_to(&machine, &mut search, None);
            }
            if let Some(dot) = &search.dot {
                dump_dot(&machine, search.reporter, dot);
            }
            let online_liveness = match &mut online {
                None => None,
                Some(online) => {
                    let verdict = with_online(&mut machine, &context, &search, |source| {
                        online.finish(source)
                    });
                    if verdict != Ok(Verdict::Holds) {
                        return SearchOutcome::Stopped {
                            reason: "a counterexample where the atoms use TLC's registers".into(),
                            checkpoint: None,
                            collisions,
                            violation: None,
                        };
                    }
                    Some(Liveness {
                        branches: Some(online.branches()),
                        verdict: Verdict::Holds,
                        events: Vec::new(),
                        unanswered: None,
                    })
                }
            };
            let (checkpoint, liveness, lasso_actions, lasso_printed) = match search.graph {
                Some(_) if online_liveness.is_some() => {
                    (None, online_liveness, Vec::new(), Vec::new())
                }
                Some(_) => {
                    let mut reals = real_states(&search, width);
                    let is_effectful = context.is_live_printing
                        || search
                            .held
                            .as_ref()
                            .is_some_and(|held| held.iter().any(|printed| !printed.is_empty()));
                    let mut is_late_printed = false;
                    let collect_warnings = is_warning
                        && !is_printing_on
                        && !settings.is_live_checked
                        && reals.is_none()
                        && !is_symmetric
                        && !context.diameter_atoms.contains(&true)
                        && !context.level_atoms.contains(&true);
                    let (tables, liveness) = loop {
                        let last_diameter = Some(search.depth.max(1) as u32);
                        let answer = |machine: &mut Machine<'_>| {
                            graph_tables(
                                machine,
                                &search,
                                count,
                                count,
                                reals.as_ref(),
                                last_diameter,
                                None,
                            )
                        };
                        machine.watching_atom_warnings = collect_warnings
                            && search.warned.is_empty()
                            && !machine.has_atom_warned
                            && settings.recover.is_none()
                            && settings.distributed.is_none()
                            && settings.dfid.is_none();
                        let watched = machine.watching_atom_warnings.then(|| answer(&mut machine));
                        machine.watching_atom_warnings = false;
                        let tables = match watched {
                            Some(tables) if !machine.has_atom_warned => tables,
                            _ => {
                                machine.collecting_atom_warnings = collect_warnings;
                                let tables = answer(&mut machine);
                                machine.collecting_atom_warnings = false;
                                tables
                            }
                        };
                        let tables = match tables {
                            Ok(tables) => tables,
                            Err(reason) => {
                                if is_dump_deferred {
                                    dump_to(&machine, &mut search, None);
                                }
                                return SearchOutcome::Invariant(reason.into());
                            }
                        };
                        let (mut liveness, _) = check_liveness(
                            model,
                            &search,
                            &tables,
                            reals.as_ref(),
                            is_effectful || tables.iter().any(|table| !table.prints.is_empty()),
                            &context,
                            thread_count,
                        );
                        if liveness.verdict != Verdict::Unexpanded {
                            break (tables, liveness);
                        }
                        let expanded = match &mut reals {
                            Some(reals) => expand_reals(&mut machine, &context, &mut search, reals),
                            None => Ok(false),
                        };
                        is_late_printed |= !machine.output.is_empty();
                        machine.output.clear();
                        match expanded {
                            Ok(true) => {}
                            Ok(false) => {
                                liveness.verdict = Verdict::Declined(tla_live::UNEXPANDED.into());
                                break (tables, liveness);
                            }
                            Err(Bail(reason)) => {
                                liveness.verdict = Verdict::Declined(reason.into());
                                break (tables, liveness);
                            }
                        }
                    };
                    if let Some(unanswered) = liveness.unanswered.filter(|_| {
                        settings.is_violation_reported
                            && reals.is_none()
                            && !is_late_printed
                            && !context.diameter_atoms.contains(&true)
                            && search
                                .held
                                .as_ref()
                                .is_none_or(|held| held.iter().all(|printed| printed.is_empty()))
                            && tables.iter().all(|table| table.prints.is_empty())
                    }) && let Some(found) =
                        to_atom_failure(&context, &search, initial_states, unanswered)
                    {
                        if is_dump_deferred {
                            dump_to(&machine, &mut search, Some(unanswered.state as usize + 1));
                        }
                        return SearchOutcome::Stopped {
                            reason: ATOM_FAILED.into(),
                            checkpoint: None,
                            collisions,
                            violation: to_violation(
                                found,
                                &mut machine,
                                &context,
                                &mut search,
                                false,
                            ),
                        };
                    }
                    if collect_warnings
                        && tables.iter().any(|table| !table.prints.is_empty())
                        && !report_atom_warnings(&mut search, &tables, &liveness)
                    {
                        return SearchOutcome::Stopped {
                            reason: crate::compile::ATOM_WARNING.into(),
                            checkpoint: None,
                            collisions,
                            violation: None,
                        };
                    }
                    if let Some(held) = search.held.take() {
                        let (held, is_decided) = match liveness.verdict {
                            Verdict::Accepted { state, .. } => (
                                &held[..(state as usize + 2).min(held.len())],
                                settings.workers == 1
                                    && machine.registers.writes == startup_register_writes
                                    && tables.iter().all(|table| table.prints.is_empty()),
                            ),
                            Verdict::Declined(_) | Verdict::Unexpanded => (held.as_slice(), false),
                            _ => (held.as_slice(), true),
                        };
                        let order = (!is_late_printed && !settings.is_live_checked)
                            .then(|| {
                                order_printed(
                                    held,
                                    &tables,
                                    &liveness.events,
                                    is_decided,
                                    context.is_invariant_printing
                                        || is_distinct_read
                                        || model.actions.len() > 1,
                                )
                            })
                            .flatten();
                        let Some(order) = order else {
                            let why = match &liveness.verdict {
                                Verdict::Declined(declined) => declined.0.as_str(),
                                Verdict::Accepted { .. } => "a node that accepts every behavior",
                                _ if is_late_printed => "steps from states it didn't store",
                                _ if settings.is_live_checked => "TLA_NEXT_LIVE_CHECK",
                                _ => "prints it doesn't place in TLC's order",
                            };
                            if is_dump_deferred {
                                dump_to(&machine, &mut search, None);
                            }
                            return SearchOutcome::Stopped {
                                reason: format!(
                                    "printing where the native checker doesn't check the \
                                     temporal properties: {why}"
                                ),
                                checkpoint: None,
                                collisions,
                                violation: None,
                            };
                        };
                        for out in order {
                            match out {
                                Out::Printed(printed) => {
                                    report_printed(search.reporter, &machine.store, printed);
                                }
                                Out::InitialStates => search
                                    .reporter
                                    .initial_states(initial_states.0, initial_states.1),
                            }
                        }
                    }
                    let lasso_printed: Vec<Prints> = liveness
                        .events
                        .iter()
                        .skip_while(|&&event| event != Event::Lasso)
                        .flat_map(|event| match *event {
                            Event::Atom { atom, slot } => tables[atom as usize].printed(slot),
                            _ => &[],
                        })
                        .filter_map(|printed| match printed {
                            Printed::Values(values) => Some(values.clone()),
                            Printed::InitialStates(_) | Printed::Warning(_) => None,
                        })
                        .collect();
                    is_graph_reported =
                        liveness.verdict != Verdict::Holds || settings.is_live_checked;
                    let checkpoint = (is_graph_reported && settings.handoff_on_stop).then(|| {
                        Box::new(graph_checkpoint(
                            &mut machine,
                            &search,
                            count,
                            count,
                            0,
                            tables
                                .into_iter()
                                .zip(&context.diameter_atoms)
                                .map(|(table, &is_diameter_read)| {
                                    if !is_diameter_read {
                                        return table;
                                    }
                                    Table {
                                        answers: Vec::new(),
                                        is_from_steps: false,
                                        unknown: Some("TLCGet(\"diameter\")".into()),
                                        prints: Vec::new(),
                                    }
                                })
                                .collect(),
                            search.possible.clone(),
                        ))
                    });
                    let lasso_actions = match &liveness.verdict {
                        Verdict::Lasso {
                            path, loop_start, ..
                        } => label_lasso(&mut machine, &context, &mut search, path, *loop_start)
                            .unwrap_or_default(),
                        _ => Vec::new(),
                    };
                    (checkpoint, Some(liveness), lasso_actions, lasso_printed)
                }
                None => (None, None, Vec::new(), Vec::new()),
            };
            let counts = Counts {
                generated: search.generated,
                distinct: count as u64,
                queued: (count - search.expanding) as u64,
                depth: if search.generated == 0 {
                    0
                } else {
                    search.depth.max(1)
                },
                initial_generated: initial_states.0,
                initial_distinct: initial_states.1,
                out_degrees,
            };
            if is_dump_deferred {
                let stuttered = match liveness.as_ref().map(|liveness| &liveness.verdict) {
                    Some(Verdict::Accepted { state, .. }) => Some(*state as usize + 1),
                    _ => None,
                };
                dump_to(&machine, &mut search, stuttered);
            }
            let value_count = machine.store.value_count();
            let violation = match liveness.as_ref().map(|liveness| &liveness.verdict) {
                Some(Verdict::Lasso {
                    path, loop_start, ..
                }) if settings.is_violation_reported => to_lasso(
                    &mut machine,
                    &context,
                    &search,
                    (path, *loop_start),
                    &lasso_actions,
                    lasso_printed,
                    &counts,
                ),
                Some(Verdict::Accepted {
                    state,
                    path,
                    violated,
                }) if settings.is_violation_reported
                    && search.states.key_width.is_none()
                    && !is_symmetric =>
                {
                    to_accepted(
                        &mut machine,
                        &context,
                        &mut search,
                        initial_states,
                        *state,
                        path,
                        violated.clone(),
                    )
                }
                _ => None,
            };
            SearchOutcome::Complete {
                counts: Box::new(counts),
                checkpoint,
                liveness,
                lasso_actions,
                violation,
                value_count,
                threads: threads_used,
                collisions,
                possible: search.possible.clone(),
                registers: None,
                fingerprints: search.states.into_fingerprints(),
            }
        }
        Err(bail) if !is_past_initial => {
            if search.violation.is_none() && is_noted_failure(bail.0) {
                let count = search.states.count() as u64;
                search.violation = Some(Found {
                    kind: ViolationKind::Error {
                        site: ErrorSite::Init,
                    },
                    parent: None,
                    last: None,
                    fingerprint: None,
                    random: None,
                    replayed: None,
                    counts: StopCounts {
                        generated: search.generated,
                        distinct: count,
                        queued: count,
                        // TLC's depth is 1 once it has written a state.
                        depth: u64::from(count > 0),
                        ..StopCounts::default()
                    },
                });
            }
            // TLC adds each initial state to the behavior graphs before it checks it, and fails
            // where an atom fails to evaluate, which the engine leaves to the interpreter.
            let violation = search
                .violation
                .take()
                .filter(|_| settings.is_violation_reported)
                .filter(|found| {
                    let is_before_states = search.states.count() == 0
                        && (found.last.is_none()
                            || matches!(
                                found.kind,
                                ViolationKind::Error {
                                    site: ErrorSite::InitialConstraint(_) | ErrorSite::InitialView
                                }
                            ));
                    // TLC checks the constraints of an initial state and fingerprints it before
                    // it adds it to the behavior graphs (`DoInitFunctor.addElement`), so a
                    // failure before the first state it adds evaluates no atom.
                    match &online {
                        Some(online) => !online.asks_initial_states() || is_before_states,
                        None => {
                            is_before_states
                                || search.graph.is_none()
                                || matches!(
                                    found.kind,
                                    ViolationKind::Error {
                                        site: ErrorSite::InitialAtom { .. }
                                    }
                                )
                                || answers_initial_atoms(&mut machine, &context, &search, found)
                        }
                    }
                });
            if violation.is_some() {
                for printed in search.held.take().iter().flatten().flatten() {
                    report_printed(search.reporter, &machine.store, printed);
                }
                search.flush(&mut machine);
            }
            SearchOutcome::Stopped {
                reason: bail.0.to_string(),
                checkpoint: None,
                collisions,
                violation: violation.and_then(|found| {
                    to_violation(
                        found,
                        &mut machine,
                        &context,
                        &mut search,
                        is_printing || is_warning,
                    )
                }),
            }
        }
        Err(bail) => {
            let count = checkpoint_count;
            let is_kept = search.graph.is_none() || count <= MAXIMUM_GRAPH_STATES;
            if let Some(path) = settings.state_log.as_ref().filter(|_| is_kept) {
                write_state_log(
                    path,
                    &variables,
                    &search.states,
                    &machine.store,
                    &Logged {
                        count,
                        stopped: Some(bail.0),
                        expanding: search.expanding,
                        graph: None,
                    },
                );
            }
            if settings.is_dumped {
                // TLC writes a state as it adds it to its set: the states the stopping expansion
                // found too, and the state that stopped it where TLC counted that one as found.
                let found = search.states.count();
                let recovered = search.recovered();
                let mut states = search.states.ids.range(recovered..found);
                let mut parents = search.states.parents.range(recovered..found);
                if let Some(Found {
                    last: Some(last),
                    counts,
                    ..
                }) = &search.violation
                    && counts.distinct == found as u64 + 1
                {
                    states.to_mut().extend_from_slice(last);
                    parents.to_mut().push(search.expanding as i32);
                }
                // TLC writes the interrupted state's stuttering step before replay.
                dump(
                    &machine,
                    search.reporter,
                    (&states, &parents),
                    width,
                    recovered,
                    is_live_dumped.then_some(search.expanding + 1),
                );
            }
            if let Some(dot) = &search.dot {
                dump_dot(&machine, search.reporter, dot);
            }
            let checkpoint = if !settings.handoff_on_stop {
                None
            } else if search.graph.is_none() {
                let states = &search.states;
                let store = &machine.store;
                Some(Box::new(Checkpoint {
                    expanding: search.expanding as u64,
                    count: count as u64,
                    generated: checkpoint_generated,
                    initial_generated: search.initial_generated,
                    out_degrees,
                    states: share_states(store, &states.ids, count),
                    parents: states.parents.all(count).into_owned(),
                    keys: states.key_width.map(|key_width| {
                        (share_states(store, &states.keys, count), key_width as u32)
                    }),
                    graph: None,
                    possible: checkpoint_possible.clone(),
                    startup: share_startup(&mut machine, &context).ok(),
                    startup_random,
                    symmetry: named_group.clone(),
                }))
            } else if !is_kept
                || search.states.key_width.is_some()
                || search.held.is_some()
                || online.is_some()
            {
                None
            } else {
                let expanding = search.expanding;
                match graph_tables(&mut machine, &search, expanding, count, None, None, None) {
                    Ok(tables) => Some(Box::new(graph_checkpoint(
                        &mut machine,
                        &search,
                        expanding,
                        count,
                        expanding,
                        tables,
                        checkpoint_possible.clone(),
                    ))),
                    Err(reason) => return SearchOutcome::Invariant(reason.into()),
                }
            };
            let is_traced = settings.is_violation_reported;
            let found = search.violation.take().filter(|_| is_traced);
            let mut stop_added = None;
            let mut stop_accepted = None;
            let mut found = found;
            if let Some(stop) = &mut found
                && let Some(parent) = stop.parent
            {
                let is_lone = search.expanding == search.chain_expansions
                    && search.states.count() == search.expanding + 1;
                // A worker that printed as another may have prints as the worker that stops
                // reports the stop, as does one that evaluates the atoms of a state it expanded
                // once it enqueued the successors another worker stops in
                // (`Worker.doNextCheckLiveness`).
                let is_print_raced = machine.worker_prints.is_raced
                    || (settings.workers > 1
                        && context.is_live_printing
                        && search.states.count() > 1);
                stop.counts.is_raced = is_print_raced
                    || !is_lone && (stop.counts.queued > 0 || search.is_trace_contested(parent));
            }
            if let Some(stop) = &found
                && online.is_none()
                && !(matches!(
                    stop.kind,
                    ViolationKind::Error {
                        site: ErrorSite::Next
                    }
                ) && bail.0 == INCOMPLETE_SUCCESSOR)
                && search.graph.is_some()
                && search.held.is_some()
            {
                let is_complete = get_stop_completeness(&context, model, &search, stop);
                let is_printed = is_printed_past_initial(&mut machine, &context, &search, stop);
                let is_held_past_initial = search
                    .held
                    .as_ref()
                    .is_some_and(|held| held.iter().skip(1).any(|printed| !printed.is_empty()));
                let placed = match is_complete {
                    Ok(_) => Some(place_stop_prints(
                        &mut machine,
                        &context,
                        model,
                        &mut search,
                        stop,
                        initial_states,
                        &|machine, search, expanded, count| {
                            graph_tables(machine, search, expanded, count, None, None, None)
                        },
                    )),
                    Err(why) if is_printed && is_held_past_initial => Some(Err(why)),
                    Err(_) => None,
                };
                match placed {
                    Some(Ok(added)) => stop_added = Some(added),
                    Some(Err(_))
                        if !is_printed_past_initial(&mut machine, &context, &search, stop) => {}
                    Some(Err(why)) => {
                        online_declined = Some(why.into());
                        found = None;
                    }
                    None => {}
                }
            }
            // TLC's worker adds the state it stopped at to the behavior graphs once it has reported
            // the invariant or the action property a step violates (`Worker#doNextCheckLiveness`),
            // with the successors `isSeenState` put in its `SetOfStates` before the checks, the
            // violating one among them. Where that addition reaches a tableau node that accepts
            // every behavior, TLC reports the temporal properties violated as well
            // (`LiveCheck#printErrorTrace`), which the engine follows where no atom prints and the
            // stored states are the ones TLC prints.
            if let Some(stop) = &found
                && matches!(
                    stop.kind,
                    ViolationKind::Invariant(_) | ViolationKind::ActionProperty(_)
                )
                && online.is_none()
                && search.graph.is_some()
                && tla_live::may_accept(&context.live)
            {
                let expanding = search.expanding;
                let count = search.states.count();
                let output = machine.output.clone();
                let graph = search.graph.as_mut().expect("a graph");
                let (offsets, partial, stopped) =
                    (graph.edge_offsets.len(), graph.partial, graph.stopped);
                if stop_added.is_none() {
                    graph.edge_offsets.push(graph.edges.len() as u32);
                    graph.partial = Some(expanding);
                    if let (Some(fingerprint), Some(last)) = (graph.stopped.take(), &stop.last) {
                        search
                            .states
                            .push(last, &[], fingerprint, expanding as i32, 0);
                    }
                }
                let added = search.states.count();
                let graph = search.graph.as_ref().expect("a graph");
                let is_stored = graph.edges[graph.edge_offsets[expanding] as usize..]
                    .iter()
                    .all(|&target| (target as usize) < added);
                let tables = is_stored
                    .then(|| {
                        graph_tables(
                            &mut machine,
                            &search,
                            expanding + 1,
                            added,
                            None,
                            None,
                            None,
                        )
                        .ok()
                    })
                    .flatten();
                let is_followed = stop_added.is_none()
                    && search.states.key_width.is_none()
                    && !is_symmetric
                    && !context.diameter_atoms.contains(&true)
                    && tables
                        .as_ref()
                        .is_some_and(|tables| tables.iter().all(|table| table.prints.is_empty()))
                    && search
                        .held
                        .as_ref()
                        .is_none_or(|held| held.iter().all(|printed| printed.is_empty()));
                let accepted = tables
                    .and_then(|tables| {
                        accepted_at(model, &context, &search, &tables, expanding + 1, added)
                    })
                    .flatten();
                let accepted = match accepted {
                    Some(Verdict::Accepted {
                        state,
                        path,
                        violated,
                    }) if state as usize == expanding => Some(is_followed.then(|| {
                        Box::new(AcceptedTrace {
                            states: path
                                .iter()
                                .map(|&index| search.states.state(index).into_owned())
                                .collect(),
                            violated,
                        })
                    })),
                    _ => None,
                };
                machine.output = output;
                search.states.truncate(count);
                let graph = search.graph.as_mut().expect("a graph");
                graph.edge_offsets.truncate(offsets);
                graph.partial = partial;
                graph.stopped = stopped;
                match accepted {
                    Some(Some(accepted)) => stop_accepted = Some(accepted),
                    Some(None) => {
                        online_declined = Some(STOPPED_STATE_ACCEPTED.into());
                        found = None;
                    }
                    None => {}
                }
            }
            // TLC adds each state it expands to the behavior graphs, even under -lncheck final, the
            // deadlocked state too after it reports the deadlock, and stops at the first whose
            // tableau node accepts every behavior (`LiveCheck#addNextState`): the search reports
            // its violation where TLC wouldn't, and a deadlock with the path to the node the
            // deadlocked state reaches, as on TLC's Github710d.
            let mut found = match found {
                // TLC adds a state whose next states failed to the behavior graphs, with what its
                // atoms set, which the engine doesn't follow, and, in a model with temporal
                // properties, an incomplete successor is reported otherwise (`Worker#addElement`),
                // which isn't followed here.
                Some(Found {
                    kind:
                        ViolationKind::Error {
                            site:
                                ErrorSite::Next
                                | ErrorSite::ActionConstraint(_)
                                | ErrorSite::Constraint(_),
                        },
                    ..
                }) if online.is_some()
                    || (bail.0 == INCOMPLETE_SUCCESSOR && search.graph.is_some()) =>
                {
                    None
                }
                // TLC adds a deadlocked state to the behavior graphs once it has reported the
                // deadlock, with what its atoms set, which the engine doesn't follow.
                Some(found) if online.is_some() => {
                    (!matches!(found.kind, ViolationKind::Deadlock { .. })).then_some(found)
                }
                Some(found) if stop_added.is_some() => Some(found),
                Some(mut found) if search.graph.is_some() => {
                    let mut expanded = search.expanding;
                    let mut count = count;
                    let is_deadlock = matches!(found.kind, ViolationKind::Deadlock { .. });
                    // TLC's worker adds a state whose next states failed to the behavior graphs
                    // too, with the successors Next gave before it failed and the stuttering step
                    // (`Worker#doNextCheckLiveness`), and prints the call stack of the first check
                    // that fails there in place of Next's. An action constraint that fails to
                    // evaluate fails Next so (`Worker.addElement`).
                    let is_next_failure = matches!(
                        found.kind,
                        ViolationKind::Error {
                            site: ErrorSite::Next
                                | ErrorSite::ActionConstraint(_)
                                | ErrorSite::Constraint(_)
                        }
                    );
                    if is_deadlock || is_next_failure {
                        let graph = search.graph.as_mut().expect("a graph");
                        graph.edge_offsets.push(graph.edges.len() as u32);
                        expanded += 1;
                        if is_next_failure {
                            graph.partial = Some(search.expanding);
                            count = search.states.count();
                        }
                    }
                    let is_keyed = search.states.key_width.is_none()
                        && !is_symmetric
                        && !context.diameter_atoms.contains(&true);
                    // TLC's worker adds each state it expanded before the deadlocked one to the
                    // behavior graphs as it goes, so the warnings their atoms give print before it
                    // reports the deadlock, and the deadlocked state's after the trace
                    // (`Worker.run`). Several workers race the warnings to the report.
                    let collects_warnings = is_deadlock
                        && is_keyed
                        && is_warning
                        && !is_printing_on
                        && !settings.is_live_checked
                        && !context.level_atoms.contains(&true)
                        && search
                            .held
                            .as_ref()
                            .is_none_or(|held| held.iter().all(|printed| printed.is_empty()));
                    machine.collecting_atom_warnings = collects_warnings;
                    // What the stopping expansion printed isn't an atom's.
                    let output = std::mem::take(&mut machine.output);
                    let tables =
                        graph_tables(&mut machine, &search, expanded, count, None, None, None).ok();
                    machine.output = output;
                    machine.collecting_atom_warnings = false;
                    let mut is_warned = false;
                    if collects_warnings
                        && let Some(tables) = tables
                            .as_ref()
                            .filter(|tables| tables.iter().any(|table| !table.prints.is_empty()))
                    {
                        let graph = search.graph.as_ref().expect("a graph");
                        let answers: Vec<Option<&[u8]>> = tables
                            .iter()
                            .map(|table| table.unknown.is_none().then_some(&table.answers[..]))
                            .collect();
                        let events = tla_live::added_events_with_spill(
                            &context.live,
                            &tla_live::Graph {
                                parents: &search.states.parents.all(count),
                                edge_offsets: &graph.edge_offsets[..=expanded],
                                edges: &graph.edges,
                                fingerprints: &search.states.fingerprints.all(count),
                                reals: None,
                                diameters: None,
                                levels: None,
                            },
                            &answers,
                            graph.spill.as_ref(),
                        );
                        let deadlocked = search.expanding as u32;
                        let warnings = events.ok().and_then(|events| {
                            deadlock_atom_warnings(&search, tables, &events, deadlocked)
                        });
                        match warnings {
                            Some(_) if settings.workers > 1 => {
                                online_declined = Some(RACED_ATOM_WARNINGS.into());
                            }
                            Some(warnings) => {
                                if let Some((warning, occurrences)) = warnings {
                                    for _ in 0..occurrences {
                                        search.reporter.warning(warning);
                                    }
                                }
                                is_warned = true;
                            }
                            None => {}
                        }
                    }
                    let is_unprinted = tables.as_ref().is_some_and(|tables| {
                        is_warned || tables.iter().all(|table| table.prints.is_empty())
                    });
                    let has_unplaced_prints = !is_unprinted && tables.is_some();
                    let is_followed = is_keyed
                        && is_unprinted
                        && search
                            .held
                            .as_ref()
                            .is_none_or(|held| held.iter().all(|printed| printed.is_empty()));
                    let is_deadlock_followed = is_deadlock
                        && is_keyed
                        && is_unprinted
                        && search.held.as_ref().is_none_or(|held| {
                            held.iter().skip(1).all(|printed| printed.is_empty())
                        });
                    let unanswered = tables
                        .as_ref()
                        .filter(|_| is_followed || is_deadlock)
                        .and_then(|tables| {
                            unanswered_at(
                                &context.live,
                                &search,
                                tables,
                                context
                                    .level_atoms
                                    .contains(&true)
                                    .then_some(&context.level_atoms[..]),
                                expanded,
                                count,
                            )
                        })
                        .filter(|unanswered| {
                            unanswered.is_initial
                                || (unanswered.state as usize)
                                    < search.expanding + usize::from(is_deadlock || is_next_failure)
                        });
                    let unanswered = unanswered.and_then(|unanswered| {
                        let is_stopped = is_next_failure
                            || is_deadlock
                                && !unanswered.is_initial
                                && unanswered.state as usize == search.expanding;
                        // TLC prints what the stopping expansion did before the atom that fails
                        // there, and doesn't get so far where one fails at a state before.
                        let output = std::mem::take(&mut machine.output);
                        let failure = atom_failure(&mut machine, &context, &search, unanswered);
                        machine.output.clear();
                        if unanswered.state as usize == search.expanding {
                            machine.output = output;
                        }
                        match failure {
                            Some(Ok(_)) if !is_stopped => None,
                            Some(Err(bail)) if !is_engine_limit(bail.0) => Some(Some(unanswered)),
                            _ => Some(None),
                        }
                    });
                    let verdict = tables.and_then(|tables| {
                        accepted_at(model, &context, &search, &tables, expanded, count)
                    });
                    match verdict {
                        _ if has_unplaced_prints => None,
                        _ if is_next_failure && !is_followed => None,
                        _ if unanswered.is_some() => unanswered.flatten().and_then(|unanswered| {
                            let is_stopped = unanswered.state as usize == search.expanding;
                            if !is_followed
                                && !(is_deadlock_followed && is_stopped && !unanswered.is_initial)
                            {
                                return None;
                            }
                            // TLC reported the deadlock and its trace before it added the state,
                            // and the check that fails there has no error state left to set: TLC
                            // prints its call stack and exits as for the deadlock
                            // (`Worker#doNextCheckLiveness`, `ModelChecker#doNextFailed`).
                            if is_deadlock && is_stopped && !unanswered.is_initial {
                                let extra = atom_extra(&context, &search, unanswered)?;
                                found.kind = ViolationKind::Deadlock {
                                    atom: Some(DeadlockAtom {
                                        atom: unanswered.atom,
                                        is_extra: extra.is_some(),
                                    }),
                                };
                                return Some(found);
                            }
                            if !is_next_failure || !is_stopped {
                                return to_atom_failure(
                                    &context,
                                    &search,
                                    initial_states,
                                    unanswered,
                                );
                            }
                            // An atom that fails after an action constraint did isn't reported.
                            if matches!(
                                found.kind,
                                ViolationKind::Error {
                                    site: ErrorSite::ActionConstraint(_) | ErrorSite::Constraint(_)
                                }
                            ) {
                                return None;
                            }
                            let extra = atom_extra(&context, &search, unanswered)?;
                            found.kind = ViolationKind::Error {
                                site: ErrorSite::NextAtom {
                                    atom: unanswered.atom,
                                    is_extra: extra.is_some(),
                                },
                            };
                            found.last =
                                extra.map(|extra| search.states.state(extra as u32).into_owned());
                            Some(found)
                        }),
                        Some(None) => Some(found),
                        // TLC stops at the first state whose tableau node accepts every
                        // behavior, which is the deadlocked one only where that is the last it
                        // added.
                        Some(Some(Verdict::Accepted {
                            state,
                            path,
                            violated,
                        })) if is_deadlock && state as usize == search.expanding => {
                            stop_accepted = Some(Box::new(AcceptedTrace {
                                states: path
                                    .iter()
                                    .map(|&index| search.states.state(index).into_owned())
                                    .collect(),
                                violated,
                            }));
                            Some(found)
                        }
                        _ => None,
                    }
                }
                found => found,
            };
            // An atom that fails as TLC adds the states before the one it stopped at, which the
            // engine reports in place of the stop, isn't followed past an accepting node there.
            if stop_accepted.is_some()
                && !found.as_ref().is_some_and(|found| {
                    matches!(
                        found.kind,
                        ViolationKind::Invariant(_)
                            | ViolationKind::ActionProperty(_)
                            | ViolationKind::Deadlock { atom: None }
                    )
                })
            {
                online_declined = Some(STOPPED_STATE_ACCEPTED.into());
                found = None;
            }
            // What the search printed comes before the violation, as TLC prints as it checks each
            // successor once it has it (`Worker.addElement`): that of the expansion it stopped in
            // too, and what it held back for the liveness checker's atoms to print between, unless
            // an atom printed.
            if found.is_some() && !(search.held.is_some() && context.is_live_printing) {
                if let Some(held) = search.held.take()
                    && let Some((initial, expansions)) = held.split_first()
                {
                    for printed in initial {
                        report_printed(search.reporter, &machine.store, printed);
                    }
                    search
                        .reporter
                        .initial_states(initial_states.0, initial_states.1);
                    for printed in expansions.iter().flatten() {
                        report_printed(search.reporter, &machine.store, printed);
                    }
                }
                search.flush(&mut machine);
            }
            let mut violation = found.and_then(|found| {
                to_violation(
                    found,
                    &mut machine,
                    &context,
                    &mut search,
                    is_printing || is_warning,
                )
            });
            if let Some(violation) = &mut violation {
                violation.added = stop_added;
                violation.accepted = stop_accepted;
            }
            if is_traced
                && matches!(bail.0, GRAPH_TOO_LARGE | ACCEPTED_EARLY)
                && online.is_none()
                && !is_printing
                && search.states.key_width.is_none()
                && !is_symmetric
            {
                let expanded = search.expanding;
                let accepted =
                    graph_tables(&mut machine, &search, expanded, count, None, None, None)
                        .ok()
                        .and_then(|tables| {
                            accepted_at(model, &context, &search, &tables, expanded, count)
                        })
                        .flatten();
                if let Some(Verdict::Accepted {
                    state,
                    path,
                    violated,
                }) = accepted
                {
                    violation = to_accepted(
                        &mut machine,
                        &context,
                        &mut search,
                        initial_states,
                        state,
                        &path,
                        violated,
                    );
                }
            }
            SearchOutcome::Stopped {
                reason: online_declined
                    .take()
                    .map_or_else(|| bail.0.to_string(), |why| format!("{}: {why}", bail.0)),
                checkpoint,
                collisions,
                violation,
            }
        }
    };
    let is_unordered = machine.store.has_unordered_strings();
    match outcome {
        SearchOutcome::Stopped {
            reason, collisions, ..
        } if is_unordered => SearchOutcome::Stopped {
            reason,
            checkpoint: None,
            collisions,
            violation: None,
        },
        SearchOutcome::Complete { collisions, .. } if is_unordered && is_graph_reported => {
            SearchOutcome::Stopped {
                reason: "a graph with strings the search ranked".into(),
                checkpoint: None,
                collisions,
                violation: None,
            }
        }
        SearchOutcome::Complete {
            counts,
            checkpoint,
            liveness,
            lasso_actions,
            violation,
            fingerprints,
            value_count,
            threads,
            collisions,
            possible,
            registers: _,
        } => SearchOutcome::Complete {
            counts,
            checkpoint,
            liveness,
            lasso_actions,
            violation,
            fingerprints,
            value_count,
            threads,
            collisions,
            possible,
            registers: take_registers(&mut machine),
        },
        outcome => outcome,
    }
}

// A text as JSON writes it, a lone surrogate escaped as JSON.stringify escapes it.
fn write_json_text(out: &mut String, units: &[u16]) {
    out.push('"');
    for item in char::decode_utf16(units.iter().copied()) {
        match item {
            Ok('"') => out.push_str("\\\""),
            Ok('\\') => out.push_str("\\\\"),
            Ok('\n') => out.push_str("\\n"),
            Ok('\r') => out.push_str("\\r"),
            Ok('\t') => out.push_str("\\t"),
            Ok('\u{8}') => out.push_str("\\b"),
            Ok('\u{c}') => out.push_str("\\f"),
            Ok(character) if (character as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", character as u32);
            }
            Ok(character) => out.push(character),
            Err(error) => {
                let _ = write!(out, "\\u{:04x}", error.unpaired_surrogate());
            }
        }
    }
    out.push('"');
}

fn write_encoded(out: &mut String, encoded: &EncodedStates) {
    out.push('[');
    for (index, word) in encoded.words.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        let _ = write!(out, "{word}");
    }
    out.push_str("],[");
    for (index, text) in encoded.strings.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        write_json_text(out, text);
    }
    out.push(']');
}

struct Logged<'g> {
    count: usize,
    stopped: Option<&'g str>,
    expanding: usize,
    graph: Option<&'g Graph>,
}

fn write_state_log(
    path: &str,
    variables: &[&str],
    states: &States,
    store: &Store,
    logged: &Logged<'_>,
) {
    let (count, stopped, expanding, graph) =
        (logged.count, logged.stopped, logged.expanding, logged.graph);
    let Some(mut writer) = crate::log_file::create(path) else {
        return;
    };
    let mut line = String::new();
    line.push_str("{\"version\":1,\"variables\":[");
    for (index, variable) in variables.iter().enumerate() {
        if index > 0 {
            line.push(',');
        }
        write_json_text(&mut line, &variable.encode_utf16().collect::<Vec<u16>>());
    }
    let _ = write!(line, "],\"count\":{count},\"stopped\":");
    match stopped {
        Some(reason) => write_json_text(&mut line, &reason.encode_utf16().collect::<Vec<u16>>()),
        None => line.push_str("null"),
    }
    let _ = write!(line, ",\"expanding\":{expanding},\"order\":[");
    for (index, position) in states.order.iter().enumerate() {
        if index > 0 {
            line.push(',');
        }
        let _ = write!(line, "{position}");
    }
    line.push_str("],\"strings\":[");
    for (index, text) in store.get_string_order().iter().enumerate() {
        if index > 0 {
            line.push(',');
        }
        write_json_text(&mut line, text);
    }
    line.push(']');
    if let Some(key_width) = states.key_width {
        let _ = write!(line, ",\"keyWidth\":{key_width}");
    }
    line.push_str("}\n");
    let mut actions = vec![-1i64; count];
    if let Some(Graph {
        edges,
        labels: Some(labels),
        ..
    }) = graph
    {
        let mut is_reached = vec![false; count];
        for (edge, &target) in edges.iter().enumerate() {
            let target = target as usize;
            if target >= count || is_reached[target] || states.parents.get(target) == -1 {
                continue;
            }
            is_reached[target] = true;
            actions[target] = i64::from(labels[edge]);
        }
    }
    let width = states.width;
    for (index, action) in actions.iter().enumerate() {
        let _ = write!(
            line,
            "[{index},{},{action},\"{:016x}\",",
            states.parents.get(index),
            states.fingerprints.get(index)
        );
        let encoded = states.encode(store, &states.ids.read(index), width, 1);
        write_encoded(&mut line, &encoded);
        if let Some(key_width) = states.key_width {
            line.push(',');
            let encoded = states.encode(store, &states.keys.read(index), key_width, 1);
            write_encoded(&mut line, &encoded);
        }
        line.push_str("]\n");
        if line.len() > 1 << 20 {
            let _ = writer.write_all(line.as_bytes());
            line.clear();
        }
    }
    let _ = writer.write_all(line.as_bytes());
    let _ = writer.flush();
}

const REPLAY_FOUND: Bail = Bail("replayed target state");

// Rebuilds any prefix states whose id chunks were released after their BFS level finished,
// replaying Init / Next deterministically to each recorded 0-based raw generated ordinal.
fn reconstruct_path(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    search: &Search<'_, States>,
    path: &[u32],
) -> Outcome<Vec<Vec<Id>>> {
    if path.is_empty() {
        return Ok(Vec::new());
    }
    let states = &search.states;
    if !states.ids.is_released(path[0] as usize) {
        return Ok(path
            .iter()
            .map(|&index| states.state(index).into_owned())
            .collect());
    }
    let output_at = machine.output.len();
    let unassigned = vec![UNASSIGNED; context.width];
    let replay_initial = |machine: &mut Machine<'_>, target: u32| -> Outcome<Vec<Id>> {
        machine.set_current(&unassigned, 0);
        machine.set_next(&unassigned);
        machine.reset_assigned();
        let zero = machine.store.int(0)?;
        machine.set_slot(LEVEL_SLOT, zero);
        machine.is_before_initial_state = true;
        let mut seen = 0u32;
        let mut found = None;
        let walked = (context.init)(machine, &mut |machine: &mut Machine<'_>| {
            machine.is_before_initial_state = false;
            if seen == target {
                found = Some(machine.current().to_vec());
                return Err(REPLAY_FOUND);
            }
            seen += 1;
            Ok(())
        });
        machine.is_before_initial_state = false;
        match walked {
            Err(bail) if bail == REPLAY_FOUND => Ok(found.expect("the replayed initial state")),
            Err(bail) => Err(bail),
            Ok(()) => Err(Bail("replayed initial state not found")),
        }
    };
    let replay_step =
        |machine: &mut Machine<'_>, from: &[Id], depth: i64, target: u32| -> Outcome<Vec<Id>> {
            let next = context.next.as_ref().expect("a next-state relation");
            let epoch = machine.next_epoch();
            let level = machine.store.int(depth)?;
            let next_level = machine.store.int(depth + 1)?;
            machine.set_current(from, epoch);
            machine.set_next(&unassigned);
            machine.reset_assigned();
            machine.set_slot(LEVEL_SLOT, level);
            machine.set_slot(NEXT_LEVEL_SLOT, next_level);
            let mut seen = 0u32;
            let mut found = None;
            let walked = next(machine, &mut |machine: &mut Machine<'_>| {
                if seen == target {
                    found = Some(machine.next().to_vec());
                    return Err(REPLAY_FOUND);
                }
                seen += 1;
                Ok(())
            });
            match walked {
                Err(bail) if bail == REPLAY_FOUND => Ok(found.expect("the replayed successor")),
                Err(bail) => Err(bail),
                Ok(()) => Err(Bail("replayed successor state not found")),
            }
        };
    let mut rebuilt: Vec<Vec<Id>> = Vec::with_capacity(path.len());
    let mut verified_boundary = false;
    let result = (|| -> Outcome<()> {
        for (position, &index) in path.iter().enumerate() {
            let index = index as usize;
            if !states.ids.is_released(index) {
                let resident = states.state(index as u32).into_owned();
                if cfg!(debug_assertions) && !verified_boundary && position > 0 {
                    verified_boundary = true;
                    let target = states.steps.get(index);
                    let check =
                        replay_step(machine, &rebuilt[position - 1], position as i64, target)?;
                    debug_assert_eq!(check, resident, "replayed frontier boundary state");
                }
                rebuilt.push(resident);
            } else {
                let target = states.steps.get(index);
                let state = if position == 0 {
                    replay_initial(machine, target)?
                } else {
                    replay_step(machine, &rebuilt[position - 1], position as i64, target)?
                };
                rebuilt.push(state);
            }
        }
        Ok(())
    })();
    machine.output.truncate(output_at);
    result?;
    Ok(rebuilt)
}

// The action of each step of a path of the search's states, then of the step from its last state
// to `last` when given, as TLC's `Tool#getState` finds it: for the step from one state to the
// next, the first of TLC's actions with a step from the one to the other, or `None` for the first
// state or where none does. Empty when the engine has no walk of TLC's actions.
fn label_path(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    search: &mut Search<'_, States>,
    path: &[u32],
    reconstructed: Option<&[Vec<Id>]>,
    last: Option<&[Id]>,
    is_rebuilt: bool,
) -> Outcome<Vec<Option<u32>>> {
    let Some(actions) = &context.actions else {
        return Ok(Vec::new());
    };
    let unassigned = vec![UNASSIGNED; context.width];
    let states = &search.states;
    let depths = search
        .graph
        .as_ref()
        .map(|_| get_depths(&states.parents.all(states.count())));
    let fingerprints: Vec<u64> = if is_rebuilt {
        path.iter()
            .map(|&state| states.fingerprints.get(state as usize))
            .collect()
    } else {
        Vec::new()
    };
    let mut targets: Vec<Vec<Id>> = match reconstructed {
        Some(rows) => rows[1..].to_vec(),
        None => path
            .iter()
            .skip(1)
            .map(|&state| states.state(state).into_owned())
            .collect(),
    };
    targets.extend(last.map(<[Id]>::to_vec));
    // Under SYMMETRY or a VIEW, TLC rebuilds the trace as `Tool#getState` does: each state is the
    // first successor of the one before with the fingerprint of the next state of the path.
    let mut from = match reconstructed {
        Some(rows) => rows[0].clone(),
        None => states.state(path[0]).into_owned(),
    };
    let mut labels = vec![None];
    for (position, target) in targets.iter().enumerate() {
        let depth = depths.as_ref().map_or(position as i64 + 1, |depths| {
            depths[path[position] as usize]
        });
        let level = machine.store.int(depth)?;
        let next_level = machine.store.int(depth + 1)?;
        let mut found = None;
        for (index, action) in actions.iter().enumerate() {
            let epoch = machine.next_epoch();
            machine.set_current(&from, epoch);
            machine.set_slot(LEVEL_SLOT, level);
            machine.set_slot(NEXT_LEVEL_SLOT, next_level);
            machine.set_next(&unassigned);
            machine.reset_assigned();
            let mut successors = Vec::new();
            action(machine, &mut |machine: &mut Machine<'_>| {
                if is_rebuilt {
                    successors.push(machine.next().to_vec());
                } else if successors.is_empty() && machine.next() == &target[..] {
                    successors.push(target.clone());
                }
                Ok(())
            })?;
            for successor in successors {
                let is_found = !is_rebuilt || {
                    let epoch = machine.next_epoch();
                    machine.set_current(&successor, epoch);
                    search.compute_key(machine, context, false)? == fingerprints[position + 1]
                };
                if is_found {
                    found = Some((index as u32, successor));
                    break;
                }
            }
            if found.is_some() {
                break;
            }
        }
        labels.push(found.as_ref().map(|found| found.0));
        from = found.map_or_else(|| target.clone(), |found| found.1);
    }
    Ok(labels)
}

fn to_violation(
    found: Found,
    machine: &mut Machine<'_>,
    context: &EngineContext,
    search: &mut Search<'_, States>,
    has_output_effects: bool,
) -> Option<Box<Violation>> {
    let path = found
        .parent
        .map_or_else(Vec::new, |parent| search.states.path_to(parent));
    let path_states = reconstruct_path(machine, context, search, &path).ok()?;
    let mut states = path_states.clone();
    states.extend(found.last.iter().cloned());
    states.extend(found.replayed.iter().cloned());
    let is_reduced = search.states.key_width.is_some() || search.canonicalizer.is_some();
    let unlabelled = vec![None; states.len().saturating_sub(1)];
    let labels = if path.is_empty() || is_reduced || has_output_effects {
        unlabelled
    } else {
        label_path(
            machine,
            context,
            search,
            &path,
            Some(&path_states),
            found.last.as_deref(),
            false,
        )
        .ok()
        .filter(|labels| !labels.is_empty())
        .map_or(unlabelled, |labels| labels.into_iter().skip(1).collect())
    };
    let startup = startup_values(machine, context).ok()?;
    let chosen = chosen_values(machine, context);
    let symmetry = search
        .canonicalizer
        .as_ref()
        .map(|canonicalizer| name_group(&machine.store, canonicalizer.group()));
    let is_shaped = labels.len() + 1 == states.len()
        || matches!(
            found.kind,
            ViolationKind::NoNextState
                | ViolationKind::Error {
                    site: ErrorSite::Init
                }
        ) && states.is_empty();
    let fingerprints = match found.kind {
        ViolationKind::Error {
            site: ErrorSite::Invariant(_) | ErrorSite::ActionProperty(_),
        } => {
            let count = search.states.count();
            // The liveness checker may have appended the stopped state to the trace alone.
            let last = search.graph.as_ref().and_then(|_| {
                count
                    .checked_sub(1)
                    .map(|index| search.states.fingerprints.get(index))
            });
            let set = if search.states.shards.is_some() && !search.states.set.indexed() {
                let mut ordered = search.states.fingerprints.all(count).into_owned();
                ordered.sort_unstable();
                ReplaySet::Sharded(ordered)
            } else {
                ReplaySet::Local(Box::new(std::mem::replace(
                    &mut search.states.set,
                    Visited::new(false, None, None, None),
                )))
            };
            ReplayFingerprints {
                set: Some(set),
                count,
                extra: [found.fingerprint, last],
            }
        }
        _ => ReplayFingerprints::default(),
    };
    (is_shaped && !machine.store.has_unordered_strings()).then(|| {
        Box::new(Violation {
            kind: found.kind,
            states,
            labels,
            counts: found.counts,
            holds_collapsed: machine.program.holds_collapsed(),
            store: std::mem::replace(&mut machine.store, Store::new()),
            startup,
            chosen,
            startup_random: machine.startup_random,
            random: found.random,
            symmetry,
            registers: std::mem::take(&mut machine.registers),
            possible: search.possible.clone(),
            fingerprints,
            added: None,
            accepted: None,
        })
    })
}

fn accepted_at(
    model: &Model,
    context: &EngineContext,
    search: &Search<'_, States>,
    tables: &[Table],
    expanded: usize,
    count: usize,
) -> Option<Option<Verdict>> {
    // TLC evaluates the atoms as it adds each state, and fails where the engine couldn't answer
    // one: a state predicate on any state, an ENABLED on an expanded one, as on TLC's
    // InitialLivenessEvaluationError, whose ENABLED reads an x' it never assigns. An action the
    // checker asks of no step it leaves unanswered.
    let is_answered = context.atoms.iter().zip(tables).all(|(atom, table)| {
        table.unknown.is_none()
            && match atom {
                Atom::State(_) => !table.answers[..count].contains(&UNKNOWN),
                Atom::LevelState(_) => !table.answers.contains(&UNKNOWN),
                Atom::Enabled { .. } => !table.answers[..expanded].contains(&UNKNOWN),
                Atom::Action { .. } | Atom::LevelAction { .. } | Atom::Unknown(_) => true,
            }
    });
    if !is_answered || context.is_live_printing || context.diameter_atoms.contains(&true) {
        return None;
    }
    let graph = search.graph.as_ref().expect("a graph");
    let answers: Vec<Option<&[u8]>> = tables
        .iter()
        .map(|table| table.unknown.is_none().then_some(&table.answers[..]))
        .collect();
    let properties: Vec<Vec<Term>> = model
        .live_properties
        .iter()
        .map(|property| to_terms(&property.formula))
        .collect();
    let property_terms: Vec<&[Term]> = properties.iter().map(Vec::as_slice).collect();
    tla_live::find_accepted_with_spill(
        &context.live,
        &property_terms,
        &tla_live::Graph {
            parents: &search.states.parents.all(count),
            edge_offsets: &graph.edge_offsets[..=expanded],
            edges: &graph.edges,
            fingerprints: &search.states.fingerprints.all(count),
            reals: None,
            diameters: None,
            levels: context
                .level_atoms
                .contains(&true)
                .then_some(&context.level_atoms[..]),
        },
        &answers,
        graph.spill.as_ref(),
    )
    .ok()
}

fn with_online<T>(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    search: &Search<'_, States>,
    run: impl FnOnce(&tla_live::Source<'_>) -> T,
) -> T {
    let graph = search.graph.as_ref().expect("a graph");
    let count = search.states.count();
    let live = tla_live::Graph {
        parents: &search.states.parents.all(count),
        edge_offsets: &graph.edge_offsets,
        edges: &graph.edges,
        fingerprints: &search.states.fingerprints.all(count),
        reals: None,
        diameters: None,
        levels: None,
    };
    let answers = LiveAnswers {
        machine: std::cell::RefCell::new(machine),
        atoms: &context.atoms,
        states: &search.states.ids,
        width: context.width,
        edges: &graph.edges,
    };
    run(&tla_live::Source {
        graph: &live,
        answers: &answers,
    })
}

fn add_online(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    search: &Search<'_, States>,
    online: &mut tla_live::Online,
    (state, is_initial): (u32, bool),
    declined: &mut Option<String>,
) -> Outcome<()> {
    let added = with_online(machine, context, search, |source| {
        if is_initial {
            online.add_initial_state(source, state).map(|()| None)
        } else {
            online.add_state(source, state)
        }
    });
    // TLC runs Next again from a state it adds a node of late, with what Next sets.
    let is_late = online
        .take_events()
        .iter()
        .any(|event| matches!(event, Event::Late(_)));
    match added {
        Err(reason) => {
            *declined = Some(reason.0);
            Err(Bail(ONLINE_DECLINED))
        }
        Ok(Some(_)) => Err(Bail(ONLINE_ACCEPTED)),
        Ok(None) if is_late => Err(Bail(ONLINE_LATE)),
        Ok(None) => Ok(()),
    }
}

fn answers_initial_atoms(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    search: &Search<'_, States>,
    found: &Found,
) -> bool {
    let unassigned = vec![UNASSIGNED; context.width];
    let states: Vec<Vec<Id>> = (0..search.states.count() as u32)
        .map(|index| search.states.state(index).into_owned())
        .chain(found.last.clone())
        .collect();
    !context.is_live_printing
        && states.iter().all(|state| {
            let epoch = machine.next_epoch();
            machine.set_current(state, epoch);
            machine.set_next(&unassigned);
            context.atoms.iter().all(|atom| match atom {
                Atom::State(eval) | Atom::Enabled { run: Ok(eval), .. } => eval(machine).is_ok(),
                Atom::Action { .. } | Atom::LevelAction { .. } => true,
                Atom::LevelState(_) | Atom::Enabled { run: Err(_), .. } | Atom::Unknown(_) => false,
            })
        })
}

fn atom_failure(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    search: &Search<'_, States>,
    unanswered: tla_live::Unanswered,
) -> Option<Outcome<Id>> {
    let edges = search.graph.as_ref()?.edges.len() as u32;
    let slot = match context.atoms.get(unanswered.atom as usize)? {
        Atom::Action { .. } if unanswered.slot >= edges => {
            tla_live::Slot::Stutter(unanswered.slot - edges)
        }
        Atom::Action { .. } => tla_live::Slot::Step {
            state: unanswered.state,
            edge: unanswered.slot,
        },
        _ => tla_live::Slot::State(unanswered.slot),
    };
    let atoms = &context.atoms;
    let graph = search.graph.as_ref()?;
    LiveAnswers {
        machine: std::cell::RefCell::new(machine),
        atoms,
        states: &search.states.ids,
        width: context.width,
        edges: &graph.edges,
    }
    .evaluate(unanswered.atom, slot)
    .ok()
}

fn unanswered_at(
    live: &tla_live::Formula,
    search: &Search<'_, States>,
    tables: &[Table],
    levels: Option<&[bool]>,
    expanded: usize,
    count: usize,
) -> Option<tla_live::Unanswered> {
    let graph = search.graph.as_ref()?;
    let answers: Vec<Option<&[u8]>> = tables
        .iter()
        .map(|table| table.unknown.is_none().then_some(&table.answers[..]))
        .collect();
    tla_live::find_unanswered_with_spill(
        live,
        &tla_live::Graph {
            parents: &search.states.parents.all(count),
            edge_offsets: &graph.edge_offsets[..=expanded],
            edges: &graph.edges,
            fingerprints: &search.states.fingerprints.all(count),
            reals: None,
            diameters: None,
            levels,
        },
        &answers,
        graph.spill.as_ref(),
    )
}

fn replayed_unanswered(
    live: &tla_live::Formula,
    search: &Search<'_, States>,
    tables: &[Table],
    levels: Option<&[bool]>,
    count: usize,
    found: usize,
) -> Option<tla_live::Unanswered> {
    let graph = search.graph.as_ref()?;
    let answers: Vec<Option<&[u8]>> = tables
        .iter()
        .map(|table| table.unknown.is_none().then_some(&table.answers[..]))
        .collect();
    let parents: Vec<i32> = search
        .states
        .parents
        .all(count)
        .iter()
        .enumerate()
        .map(|(state, &parent)| if state < found { 0 } else { parent })
        .collect();
    tla_live::find_unanswered_with_spill(
        live,
        &tla_live::Graph {
            parents: &parents,
            edge_offsets: &graph.edge_offsets[..=0],
            edges: &graph.edges,
            fingerprints: &search.states.fingerprints.all(count),
            reals: None,
            diameters: None,
            levels,
        },
        &answers,
        graph.spill.as_ref(),
    )
}

fn atom_extra(
    context: &EngineContext,
    search: &Search<'_, States>,
    unanswered: tla_live::Unanswered,
) -> Option<Option<usize>> {
    let graph = search.graph.as_ref()?;
    let state = unanswered.state as usize;
    let slot = unanswered.slot as usize;
    // TLC fails adding an initial state before it reports the initial states, where the search
    // looks for it.
    if unanswered.is_initial {
        return None;
    }
    match context.atoms.get(unanswered.atom as usize)? {
        Atom::State(_) => Some((slot != state).then_some(slot)),
        Atom::Enabled { .. } => (slot == state).then_some(None),
        Atom::Action { .. } => {
            let edges = graph.edges.len();
            if slot >= edges {
                return (slot - edges == state).then_some(Some(state));
            }
            let range = graph.edge_offsets[state] as usize..graph.edge_offsets[state + 1] as usize;
            range
                .contains(&slot)
                .then(|| Some(graph.edges[slot] as usize))
        }
        Atom::LevelState(_) | Atom::LevelAction { .. } | Atom::Unknown(_) => None,
    }
}

fn to_atom_failure(
    context: &EngineContext,
    search: &Search<'_, States>,
    initial_states: (u64, u64),
    unanswered: tla_live::Unanswered,
) -> Option<Found> {
    let graph = search.graph.as_ref()?;
    let state = unanswered.state as usize;
    let extra = atom_extra(context, search, unanswered)?;
    let sum = |counts: &[u32]| {
        counts[..=state]
            .iter()
            .map(|&count| u64::from(count))
            .sum::<u64>()
    };
    let distinct = initial_states.1 + sum(&graph.new_counts);
    let mut out_degrees = [0u64; OUT_DEGREE_BUCKETS];
    for &count in &graph.new_counts[..=state] {
        out_degrees[(count as usize).min(OUT_DEGREE_BUCKETS - 1)] += 1;
    }
    Some(Found {
        kind: ViolationKind::Error {
            site: ErrorSite::Atom {
                atom: unanswered.atom,
                is_extra: extra.is_some(),
            },
        },
        parent: Some(state),
        last: extra.map(|extra| search.states.state(extra as u32).into_owned()),
        fingerprint: None,
        random: None,
        replayed: None,
        counts: StopCounts {
            generated: initial_states.0 + sum(&graph.successor_counts),
            distinct,
            queued: distinct - state as u64 - 1,
            depth: u64::from(graph.diameters[state]),
            out_degrees,
            is_lone_expansion: false,
            is_raced: false,
            is_dfid_replayed: false,
        },
    })
}

fn to_accepted(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    search: &mut Search<'_, States>,
    initial_states: (u64, u64),
    state: u32,
    path: &[u32],
    violated: Vec<usize>,
) -> Option<Box<Violation>> {
    if path.is_empty() {
        return None;
    }
    let labels = match &context.actions {
        Some(_) => label_path(machine, context, search, path, None, None, false)
            .ok()?
            .into_iter()
            .skip(1)
            .collect(),
        None => vec![None; path.len() - 1],
    };
    if machine.store.has_unordered_strings() {
        return None;
    }
    let startup = startup_values(machine, context).ok()?;
    let chosen = chosen_values(machine, context);
    let graph = search.graph.as_ref()?;
    let state = state as usize;
    let sum = |counts: &[u32]| {
        counts[..=state]
            .iter()
            .map(|&count| u64::from(count))
            .sum::<u64>()
    };
    let distinct = initial_states.1 + sum(&graph.new_counts);
    let queued = distinct - state as u64 - 1;
    let counts = StopCounts {
        generated: initial_states.0 + sum(&graph.successor_counts),
        distinct,
        queued,
        depth: u64::from(graph.diameters[state]),
        // TLC's worker enqueues a state's successors before it adds the state to the behavior
        // graphs (`Worker.run`), so its other workers go on with them as it stops. They enqueue the
        // states of a level in any order as well, so the last one here may not be the last there:
        // only the initial states, and levels of one state each, come in one order.
        is_raced: machine.program.workers > 1
            && (queued > 0
                || state as u64 >= initial_states.1
                    && !(initial_states.1 == 1
                        && (1..=state).all(|at| search.states.parent(at) == Some(at as i32 - 1)))),
        ..StopCounts::default()
    };
    let width = search.possible.len();
    let possible = graph.possible[state * width..(state + 1) * width].to_vec();
    Some(Box::new(Violation {
        kind: ViolationKind::Accepted { violated },
        states: path
            .iter()
            .map(|&index| search.states.state(index).into_owned())
            .collect(),
        labels,
        counts,
        holds_collapsed: machine.program.holds_collapsed(),
        store: std::mem::replace(&mut machine.store, Store::new()),
        startup,
        chosen,
        startup_random: machine.startup_random,
        random: None,
        symmetry: None,
        registers: std::mem::take(&mut machine.registers),
        possible,
        fingerprints: ReplayFingerprints::default(),
        added: None,
        accepted: None,
    }))
}

fn to_lasso(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    search: &Search<'_, States>,
    (path, loop_start): (&[u32], usize),
    actions: &[Option<u32>],
    printed: Vec<Prints>,
    counts: &Counts,
) -> Option<Box<Violation>> {
    let is_reduced = search.states.key_width.is_some() || search.canonicalizer.is_some();
    // A cycle that ends in its first state is printed as stuttering there, as TLC's
    // `LiveWorker.printTrace` finds the last state's fingerprint the cycle state's.
    let is_stuttering = loop_start + 1 == path.len() || path.last() == path.get(loop_start);
    let (labels, loop_label) = match actions.split_last() {
        Some((&loop_label, steps))
            if !is_reduced
                && actions.len() == path.len()
                && (is_stuttering || loop_label.is_some()) =>
        {
            (steps.to_vec(), loop_label)
        }
        _ => (vec![None; path.len().saturating_sub(1)], None),
    };
    let startup = startup_values(machine, context).ok()?;
    let chosen = chosen_values(machine, context);
    let symmetry = search
        .canonicalizer
        .as_ref()
        .map(|canonicalizer| name_group(&machine.store, canonicalizer.group()));
    (!machine.store.has_unordered_strings()).then(|| {
        Box::new(Violation {
            kind: ViolationKind::Lasso {
                loop_start,
                loop_label,
                printed,
                is_level_read: context.level_atoms.contains(&true),
            },
            states: path
                .iter()
                .map(|&index| search.states.state(index).into_owned())
                .collect(),
            labels,
            counts: StopCounts {
                generated: counts.generated,
                distinct: counts.distinct,
                queued: counts.queued,
                depth: counts.depth,
                ..StopCounts::default()
            },
            holds_collapsed: machine.program.holds_collapsed(),
            store: std::mem::replace(&mut machine.store, Store::new()),
            startup,
            chosen,
            startup_random: machine.startup_random,
            random: None,
            symmetry,
            registers: std::mem::take(&mut machine.registers),
            possible: search.possible.clone(),
            fingerprints: ReplayFingerprints::default(),
            added: None,
            accepted: None,
        })
    })
}

fn label_lasso(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    search: &mut Search<'_, States>,
    path: &[u32],
    loop_start: usize,
) -> Outcome<Vec<Option<u32>>> {
    let is_stuttering = loop_start + 1 == path.len();
    let mut closed = path.to_vec();
    if !is_stuttering {
        closed.push(path[loop_start]);
    }
    let is_rebuilt = search.states.key_width.is_some();
    let mut labels = label_path(machine, context, search, &closed, None, None, is_rebuilt)?;
    if labels.is_empty() {
        return Ok(labels);
    }
    labels.remove(0);
    if is_stuttering {
        labels.push(None);
    }
    Ok(labels)
}

pub(crate) fn report_printed(reporter: &mut dyn Reporter, store: &Store, printed: &Printed) {
    match printed {
        Printed::Values(values) => reporter.print(store, values),
        Printed::InitialStates(count) => reporter.initial_states_progress(*count),
        Printed::Warning(warning) => reporter.warning(warning),
    }
}

type GraphTables<'t> = dyn Fn(&mut Machine<'_>, &Search<'_, States>, usize, usize) -> Result<Vec<Table>, &'static str>
    + 't;

// Where a search that held what it printed for the liveness checker stopped, at a deadlock, a
// violation or a failure of Next or of an invariant: TLC printed as it searched, adding each state
// it expanded to the behavior graphs right after it, up to the stop, then, once it has reported
// the stop, adds the state it stopped at, with the successors it put in its set before it stopped
// and the stuttering step (`Worker.run`, `Worker#doNextCheckLiveness`). Reports what TLC printed
// before the stop, and returns what it prints adding that state, or why the engine doesn't follow
// TLC there, leaving the search as it was.
fn place_stop_prints(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    model: &Model,
    search: &mut Search<'_, States>,
    found: &Found,
    initial_states: (u64, u64),
    graph_tables: &GraphTables<'_>,
) -> Result<Vec<Prints>, &'static str> {
    let output = machine.output.clone();
    let held = search.held.clone();
    let count = search.states.count();
    let graph = search.graph.as_ref().expect("a graph");
    let (offsets, partial, stopped) = (graph.edge_offsets.len(), graph.partial, graph.stopped);
    let placed = place_held_prints(
        machine,
        context,
        model,
        search,
        found,
        initial_states,
        graph_tables,
    );
    if placed.is_err() {
        machine.output = output;
        search.held = held;
        search.states.truncate(count);
        let graph = search.graph.as_mut().expect("a graph");
        graph.edge_offsets.truncate(offsets);
        graph.partial = partial;
        graph.stopped = stopped;
    }
    placed
}

fn place_held_prints(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    model: &Model,
    search: &mut Search<'_, States>,
    found: &Found,
    initial_states: (u64, u64),
    graph_tables: &GraphTables<'_>,
) -> Result<Vec<Prints>, &'static str> {
    let is_replay_inexact = context.is_invariant_printing
        || context.is_action_property_printing
        || search.is_distinct_read
        || model.actions.len() > 1;
    let stopped_output = std::mem::take(&mut machine.output);
    let is_complete = get_stop_completeness(context, model, search, found)?;
    if context.is_invariant_printing
        && model
            .invariants
            .iter()
            .enumerate()
            .any(|(position, invariant)| {
                model.invariants[..position]
                    .iter()
                    .any(|earlier| earlier.root.definition == invariant.root.definition)
            })
    {
        return Err("an invariant listed twice that prints, at a stop");
    }
    let Some(mut held) = search.held.take() else {
        return Err("prints the search didn't hold");
    };
    let expanding = search.expanding;
    let graph = search.graph.as_mut().expect("a graph");
    graph.edge_offsets.push(graph.edges.len() as u32);
    if !is_complete {
        graph.partial = Some(expanding);
    }
    if let (Some(fingerprint), Some(last)) = (graph.stopped.take(), &found.last) {
        search
            .states
            .push(last, &[], fingerprint, expanding as i32, 0);
    }
    let count = search.states.count();
    let tables = graph_tables(machine, search, expanding + 1, count)
        .map_err(|_| "atoms the engine doesn't answer at a stop in a model that prints")?;
    machine.output.clear();
    let graph = search.graph.as_ref().expect("a graph");
    let answers: Vec<Option<&[u8]>> = tables
        .iter()
        .map(|table| table.unknown.is_none().then_some(&table.answers[..]))
        .collect();
    let events = tla_live::added_events_with_spill(
        &context.live,
        &tla_live::Graph {
            parents: &search.states.parents.all(count),
            edge_offsets: &graph.edge_offsets[..=expanding + 1],
            edges: &graph.edges,
            fingerprints: &search.states.fingerprints.all(count),
            reals: None,
            diameters: None,
            levels: None,
        },
        &answers,
        graph.spill.as_ref(),
    )
    .map_err(|_| "a stop the liveness checker doesn't follow in a model that prints")?;
    let stop = events
        .iter()
        .position(|&event| event == Event::Expanded(expanding as u32))
        .ok_or("a stopped state the liveness checker didn't add")?;
    held.push(stopped_output);
    let is_late = events[stop + 1..].contains(&Event::Late(expanding as u32));
    // TLC's late node of a state its search cut short runs Next from the state in full, checking
    // no invariant (`LiveCheck#addNextState`): the engine follows it where that takes the steps the
    // search took, so the late node's steps are the graph's.
    let late_output = if is_late && !is_complete {
        if matches!(found.kind, ViolationKind::Error { .. })
            && !matches!(
                found.kind,
                ViolationKind::Error {
                    site: ErrorSite::Invariant(_)
                }
            )
        {
            return Err("a late node of a state whose next states fail, which TLC fails on again");
        }
        if model.actions.len() > 1
            || !context.constraints.is_empty()
            || !context.action_constraints.is_empty()
        {
            return Err("a late node of the state a stop cut short, which prints");
        }
        let successors = run_next(machine, context, search, expanding)
            .map_err(|_| "a late node of the state a stop cut short, whose steps fail")?;
        let graph = search.graph.as_ref().expect("a graph");
        let taken = &graph.edges[graph.edge_offsets[expanding] as usize..];
        let is_taken = successors.len() == taken.len()
            && successors
                .iter()
                .zip(taken)
                .all(|(successor, &target)| search.states.state(target) == &successor[..]);
        if !is_taken {
            return Err(
                "a late node of the state a stop cut short, with steps the search didn't take",
            );
        }
        std::mem::take(&mut machine.output)
    } else {
        Vec::new()
    };
    let order = order_printed(&held, &tables, &events[..=stop], true, is_replay_inexact)
        .ok_or("prints it doesn't place in TLC's order before a stop")?;
    let mut added = Vec::new();
    for event in &events[stop + 1..] {
        let printed = match *event {
            Event::Atom { atom, slot } => tables[atom as usize].printed(slot),
            Event::Late(state) if state as usize == expanding && !is_complete => &late_output,
            Event::Late(state) => {
                let printed = &held[state as usize + 1];
                if is_replay_inexact && !printed.is_empty() {
                    return Err("prints it doesn't place in TLC's order after a stop");
                }
                printed
            }
            _ => return Err("a stop the liveness checker doesn't follow in a model that prints"),
        };
        added.extend(printed.iter().filter_map(|printed| match printed {
            Printed::Values(values) => Some(values.clone()),
            Printed::InitialStates(_) | Printed::Warning(_) => None,
        }));
    }
    for out in order {
        match out {
            Out::Printed(printed) => report_printed(search.reporter, &machine.store, printed),
            Out::InitialStates => search
                .reporter
                .initial_states(initial_states.0, initial_states.1),
        }
    }
    Ok(added)
}

fn get_stop_completeness(
    context: &EngineContext,
    model: &Model,
    search: &Search<'_, States>,
    found: &Found,
) -> Result<bool, &'static str> {
    if !model.property_invariants.is_empty()
        || !model.action_properties.is_empty()
        || !model.initial_predicates.is_empty()
    {
        return Err(
            "a stop in a model that prints, checking a property as a state or step predicate",
        );
    }
    let is_complete = match found.kind {
        ViolationKind::Deadlock { atom: None } => true,
        ViolationKind::Invariant(_)
        | ViolationKind::ActionProperty(_)
        | ViolationKind::Error {
            site: ErrorSite::Next | ErrorSite::Invariant(_),
        } => false,
        _ => return Err("a stop TLC reports otherwise in a model that prints"),
    };
    if search.states.key_width.is_some() || search.canonicalizer.is_some() {
        return Err("a stop under SYMMETRY or a VIEW in a model that prints");
    }
    if context.diameter_atoms.contains(&true) || context.level_atoms.contains(&true) {
        return Err("a stop where the atoms read TLC's diameter or level and something prints");
    }
    Ok(is_complete)
}

// The successors Next gives from the stored state, as TLC's late node of it runs Next in full
// (`TableauLiveChecker#addNextState`), with what it prints in the machine's output.
fn run_next(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    search: &Search<'_, States>,
    state: usize,
) -> Outcome<Vec<Vec<Id>>> {
    let next = context.next.as_ref().expect("a next-state relation");
    let current = search.states.state(state as u32).into_owned();
    let epoch = machine.next_epoch();
    machine.set_current(&current, epoch);
    machine.set_slot(LEVEL_SLOT, search.level_id);
    machine.set_slot(NEXT_LEVEL_SLOT, search.next_level_id);
    machine.set_next(&vec![UNASSIGNED; current.len()]);
    machine.begin_evaluation();
    machine.reset_assigned();
    machine.seed_random(search.states.fingerprints.get(state));
    let mut successors: Vec<Vec<Id>> = Vec::new();
    next(machine, &mut |machine: &mut Machine<'_>| {
        successors.push(machine.next().to_vec());
        Ok(())
    })?;
    Ok(successors)
}

fn is_printed_past_initial(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    search: &Search<'_, States>,
    found: &Found,
) -> bool {
    let is_printed = context.is_live_printing
        || !machine.output.is_empty()
        || search
            .held
            .as_ref()
            .is_some_and(|held| held.iter().skip(1).any(|printed| !printed.is_empty()));
    if is_printed || matches!(found.kind, ViolationKind::Deadlock { .. }) {
        return is_printed;
    }
    let _ =
        machine.without_registers(|machine| run_next(machine, context, search, search.expanding));
    let is_late_printed = !machine.output.is_empty();
    machine.output.clear();
    is_late_printed
}

enum Out<'p> {
    Printed(&'p Printed),
    InitialStates,
}

// During expansion, a single warning has the same output in any worker order. MP prints it at
// most twice. A warning still printable during the lasso belongs after the violation.
fn report_atom_warnings(
    search: &mut Search<'_, States>,
    tables: &[Table],
    liveness: &Liveness,
) -> bool {
    if !matches!(liveness.verdict, Verdict::Holds | Verdict::Lasso { .. }) {
        return false;
    }
    let mut warning = None;
    let mut occurrences = 0;
    let mut expanding = false;
    for event in &liveness.events {
        match *event {
            Event::Initial(_) | Event::Lasso => expanding = false,
            Event::Expanded(_) => expanding = true,
            Event::Late(_) => {}
            Event::Atom { atom, slot } => {
                for printed in tables[atom as usize].printed(slot) {
                    let Printed::Warning(current) = printed else {
                        return false;
                    };
                    if warning.is_some_and(|warning| warning != current)
                        || search.warned.keys().any(|seen| seen != current)
                    {
                        return false;
                    }
                    warning = Some(current);
                    if occurrences + search.warned.get(current).copied().unwrap_or(0) < 2 {
                        if !expanding {
                            return false;
                        }
                        occurrences += 1;
                    }
                }
            }
        }
    }
    if let Some(warning) = warning {
        for _ in 0..occurrences {
            search.reporter.warning(warning);
        }
    }
    true
}

const RACED_ATOM_WARNINGS: &str = "warnings TLC's workers may print in any order with the stop";

// The warnings the atoms give as TLC adds the states it expanded to the behavior graphs before
// the deadlocked one, as `report_atom_warnings` counts them: none of the deadlocked state's may
// print, which TLC adds once it printed the trace.
fn deadlock_atom_warnings<'t>(
    search: &Search<'_, States>,
    tables: &'t [Table],
    events: &[Event],
    deadlocked: u32,
) -> Option<Option<(&'t tla_ir::RuntimeWarning, u32)>> {
    let mut warning: Option<&tla_ir::RuntimeWarning> = None;
    let mut occurrences = 0;
    let mut expanding = false;
    let mut is_after = false;
    for event in events {
        match *event {
            Event::Initial(_) => expanding = false,
            Event::Expanded(state) => {
                expanding = true;
                is_after |= state == deadlocked;
            }
            Event::Late(_) | Event::Lasso => return None,
            Event::Atom { atom, slot } => {
                for printed in tables[atom as usize].printed(slot) {
                    let Printed::Warning(current) = printed else {
                        return None;
                    };
                    if warning.is_some_and(|warning| warning != current)
                        || search.warned.keys().any(|seen| seen != current)
                    {
                        return None;
                    }
                    warning = Some(current);
                    if occurrences + search.warned.get(current).copied().unwrap_or(0) < 2 {
                        if !expanding || is_after {
                            return None;
                        }
                        occurrences += 1;
                    }
                }
            }
        }
    }
    Some(warning.map(|warning| (warning, occurrences)))
}

fn order_printed<'p>(
    held: &'p [Vec<Printed>],
    tables: &'p [Table],
    events: &[Event],
    is_decided: bool,
    is_replay_inexact: bool,
) -> Option<Vec<Out<'p>>> {
    let is_printed = held.iter().any(|printed| !printed.is_empty())
        || tables.iter().any(|table| !table.prints.is_empty());
    if is_printed && !is_decided {
        return None;
    }
    let (initial, expansions) = held.split_first()?;
    let mut order: Vec<Out<'p>> = initial.iter().map(Out::Printed).collect();
    order.push(Out::InitialStates);
    let mut next = 0;
    let mut is_initial = false;
    for event in events {
        match *event {
            Event::Lasso => break,
            Event::Initial(_) => is_initial = true,
            Event::Expanded(state) => {
                is_initial = false;
                let end = (state as usize + 1).min(expansions.len());
                for printed in &expansions[next.min(end)..end] {
                    order.extend(printed.iter().map(Out::Printed));
                }
                next = next.max(end);
            }
            // TLC runs Next again from a stored state it adds a node of late, and prints what
            // the search printed expanding it.
            // TLC checks no invariant then, the count of distinct states has grown since, and
            // it runs Next action by action with the atoms of each action's successors between,
            // so where an invariant may print among Next's prints, anything reads that count or
            // Next has several actions, the interpreter checks from the start.
            Event::Late(state) => {
                if let Some(printed) = expansions.get(state as usize) {
                    if is_replay_inexact && !printed.is_empty() {
                        return None;
                    }
                    order.extend(printed.iter().map(Out::Printed));
                }
            }
            Event::Atom { atom, slot } => {
                let printed = tables[atom as usize].printed(slot);
                if is_initial && !printed.is_empty() {
                    return None;
                }
                order.extend(printed.iter().map(Out::Printed));
            }
        }
    }
    for printed in &expansions[next.min(expansions.len())..] {
        order.extend(printed.iter().map(Out::Printed));
    }
    Some(order)
}

struct Reals {
    width: usize,
    states: Vec<Id>,
    levels: Vec<i64>,
    positions: HashMap<Vec<Id>, u32>,
    offsets: Vec<u32>,
    targets: Vec<u32>,
    edges: Vec<u32>,
    labels: Option<Vec<u32>>,
}

impl Reals {
    fn expanded(&self) -> usize {
        self.offsets.len() - 1
    }

    fn position(&mut self, target: u32, real: &[Id], level: i64) -> u32 {
        let at = target as usize * self.width;
        if self.states[at..at + self.width] == *real {
            return target;
        }
        if let Some(&position) = self.positions.get(real) {
            return position;
        }
        self.states.extend_from_slice(real);
        self.levels.push(level);
        let position = (self.states.len() / self.width - 1) as u32;
        self.positions.insert(real.to_vec(), position);
        position
    }
}

fn get_depths(parents: &[i32]) -> Vec<i64> {
    let mut depths: Vec<i64> = Vec::with_capacity(parents.len());
    for &parent in parents {
        depths.push(parent_index(parent).map_or(1, |index| depths[index] + 1));
    }
    depths
}

fn real_states(search: &Search<'_, States>, width: usize) -> Option<Reals> {
    let graph = search.graph.as_ref()?;
    let reached = graph.reals.as_ref()?;
    let states = &search.states;
    let count = states.count();
    let depths = get_depths(&states.parents.all(count));
    let mut reals = Reals {
        width,
        states: states.ids.all(count).into_owned(),
        levels: Vec::new(),
        positions: HashMap::new(),
        offsets: graph.edge_offsets.clone(),
        targets: graph.edges.clone(),
        edges: Vec::with_capacity(graph.edges.len()),
        labels: graph.labels.clone(),
    };
    for (state, &depth) in depths.iter().enumerate() {
        let start = graph.edge_offsets[state] as usize;
        let end = graph.edge_offsets[state + 1] as usize;
        for edge in start..end {
            let target = graph.edges[edge];
            let real = &reached[edge * width..(edge + 1) * width];
            let position = reals.position(target, real, depth + 1);
            reals.edges.push(position);
        }
    }
    Some(reals)
}

fn expand_reals(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    search: &mut Search<'_, States>,
    reals: &mut Reals,
) -> Outcome<bool> {
    let width = reals.width;
    let count = search.states.count();
    let first = reals.expanded();
    let total = reals.states.len() / width;
    let walks: Vec<&Step> = match (&reals.labels, &context.actions) {
        (Some(_), Some(actions)) => actions.iter().collect(),
        _ => context.next.iter().collect(),
    };
    let unassigned = vec![UNASSIGNED; width];
    for state in first..total {
        let current = reals.states[state * width..(state + 1) * width].to_vec();
        let depth = reals.levels[state - count];
        let level = machine.store.int(depth)?;
        let next_level = machine.store.int(depth + 1)?;
        let set_current = |machine: &mut Machine<'_>| {
            let epoch = machine.next_epoch();
            machine.set_current(&current, epoch);
            machine.set_slot(LEVEL_SLOT, level);
            machine.set_slot(NEXT_LEVEL_SLOT, next_level);
        };
        let mut successors: Vec<(Vec<Id>, u32)> = Vec::new();
        for (label, walk) in walks.iter().enumerate() {
            set_current(machine);
            machine.set_next(&unassigned);
            machine.reset_assigned();
            walk(machine, &mut |machine: &mut Machine<'_>| {
                if machine.next().contains(&UNASSIGNED) {
                    return Err(Bail(INCOMPLETE_SUCCESSOR));
                }
                successors.push((machine.next().to_vec(), label as u32));
                Ok(())
            })?;
        }
        for (successor, label) in successors {
            let epoch = machine.next_epoch();
            machine.set_current(&successor, epoch);
            machine.set_slot(LEVEL_SLOT, next_level);
            if !holds_all_changed_none(machine, context)? {
                continue;
            }
            let fingerprint = search.compute_key(machine, context, false)?;
            set_current(machine);
            machine.set_next(&successor);
            if !holds_all(machine, &context.action_constraints)? {
                continue;
            }
            let target = search
                .states
                .find(&search.key, fingerprint)?
                .map_err(|_| Bail("a step to a state the search didn't find"))?;
            let position = reals.position(target, &successor, depth + 1);
            reals.targets.push(target);
            reals.edges.push(position);
            if let Some(labels) = &mut reals.labels {
                labels.push(label);
            }
        }
        reals.offsets.push(reals.targets.len() as u32);
    }
    Ok(first < total)
}

pub(crate) fn to_terms(terms: &[LiveTerm]) -> Vec<Term> {
    terms
        .iter()
        .map(|&term| match term {
            LiveTerm::Boolean(value) => Term::Boolean(value),
            LiveTerm::State(atom) => Term::State(atom),
            LiveTerm::Enabled(atom) => Term::Enabled(atom),
            LiveTerm::Action { atom, enabled } => Term::Action { atom, enabled },
            LiveTerm::Not => Term::Not,
            LiveTerm::Always => Term::Always,
            LiveTerm::Eventually => Term::Eventually,
            LiveTerm::Next => Term::Next,
            LiveTerm::And(count) => Term::And(count),
            LiveTerm::Or(count) => Term::Or(count),
        })
        .collect()
}

fn check_liveness(
    model: &Model,
    search: &Search<'_, States>,
    tables: &[Table],
    reals: Option<&Reals>,
    is_effectful: bool,
    context: &EngineContext,
    threads: usize,
) -> (Liveness, u64) {
    let (diameter_atoms, level_atoms) = (&context.diameter_atoms, &context.level_atoms);
    let graph = search.graph.as_ref().expect("a graph");
    // Under SYMMETRY or a VIEW, TLC names the violated properties from the trace it rebuilds, of
    // states the graph doesn't hold, so the checker names none.
    let properties: Vec<Vec<Term>> = model
        .live_properties
        .iter()
        .filter(|_| reals.is_none())
        .map(|property| to_terms(&property.formula))
        .collect();
    let property_terms: Vec<&[Term]> = properties.iter().map(Vec::as_slice).collect();
    let answers: Vec<Option<&[u8]>> = tables
        .iter()
        .map(|table| table.unknown.is_none().then_some(&table.answers[..]))
        .collect();
    tla_live::check_with_spill(
        &context.live,
        &property_terms,
        &tla_live::Graph {
            parents: &search.states.parents.all(search.states.count()),
            edge_offsets: reals.map_or(&graph.edge_offsets, |reals| &reals.offsets),
            edges: reals.map_or(&graph.edges, |reals| &reals.targets),
            fingerprints: &search.states.fingerprints.all(search.states.count()),
            reals: reals.map(|reals| &reals.edges[..]),
            diameters: diameter_atoms.contains(&true).then(|| tla_live::Diameters {
                states: &graph.diameters,
                last: search.depth.max(1) as u32,
                atoms: diameter_atoms,
            }),
            levels: level_atoms.contains(&true).then_some(&level_atoms[..]),
        },
        &answers,
        is_effectful,
        threads,
        graph.spill.as_ref(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checks_the_labelled_actions_on_shared_levels() {
        let mut ir = tla_ir::decode(include_bytes!(concat!(
            "../../../tests/conformance/ir/tlc/tlatools/org.lamport.tlatools/",
            "test-model/examples/SpecifyingSystems/Liveness/LiveHourClock.ir"
        )))
        .unwrap();
        ir.model.is_labelled = true;
        let settings = Settings {
            threads: 2,
            minimum_shared_level: 1,
            is_live_checked: true,
            ..Settings::default()
        };
        let check = |ir: &Ir| crate::on_nesting_stack(|| search(ir, &settings, &mut Quiet));
        let SearchOutcome::Complete {
            threads, counts, ..
        } = check(&ir)
        else {
            panic!("expected the labelled actions to match Next");
        };
        assert_eq!(
            (counts.generated, counts.distinct, counts.depth),
            (24, 12, 1)
        );
        if std::thread::available_parallelism().is_ok_and(|cores| cores.get() > 1) {
            assert_eq!(threads, 2);
        }
        let next = ir.model.next.unwrap();
        ir.model.next = Some(ir.nodes.arena.len() as NodeId);
        ir.nodes.arena.push(tla_ir::Node {
            kind: tla_ir::NodeKind::Or(vec![next, next]),
            ..ir.nodes.arena[next as usize].clone()
        });
        assert!(matches!(check(&ir), SearchOutcome::Invariant(reason) if reason == OTHER_STEPS));
    }

    #[test]
    fn merges_action_partitions_and_replays_a_deadlocked_parent() {
        use tla_front::model::{ModelOptions, ModelSources, lower_front_ranking_of};

        let model = lower_front_ranking_of(
            &ModelSources {
                source: r"---- MODULE Choices ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \E i \in {1, 2, 3, 4} :
    \/ x < 3 /\ x' = x + 1
    \/ i = 2 /\ x < 2 /\ x' = x
====
",
                load_module: &|_| None,
                load_class: &|_| None,
            },
            "INIT Init\nNEXT Next\n",
            &ModelOptions {
                libraries: &[],
                version: None,
                is_warning_enabled: true,
                is_spec_described: false,
                random_seed: 0,
                root_extendees: &[],
            },
            &|_, _, _| Vec::new(),
        )
        .unwrap();
        let mut ir = tla_ir::decode(&model.ir).unwrap();
        let run = |ir: &Ir, threads| {
            crate::on_nesting_stack(|| {
                search(
                    ir,
                    &Settings {
                        threads,
                        minimum_shared_level: 1,
                        is_violation_reported: true,
                        ..Settings::default()
                    },
                    &mut Quiet,
                )
            })
        };
        ir.model.check_deadlock = false;
        let outcomes = [1, 4].map(|threads| {
            let SearchOutcome::Complete {
                counts,
                fingerprints,
                threads,
                ..
            } = run(&ir, threads)
            else {
                panic!("a complete search");
            };
            (counts, fingerprints.discovery_order().into_owned(), threads)
        });
        let [scalar, shared] = outcomes;
        assert_eq!(scalar.0, shared.0);
        assert_eq!(scalar.1, shared.1);
        assert_eq!(
            (shared.0.generated, shared.0.distinct, shared.0.depth),
            (15, 4, 4)
        );
        assert_eq!(
            shared.2,
            std::thread::available_parallelism().map_or(1, |cores| cores.get().min(4))
        );

        ir.model.check_deadlock = true;
        for threads in [1, 2, 4] {
            let SearchOutcome::Stopped {
                violation: Some(found),
                ..
            } = run(&ir, threads)
            else {
                panic!("a deadlock");
            };
            assert!(matches!(found.kind, ViolationKind::Deadlock { .. }));
            let counts = found.counts;
            assert_eq!(
                (
                    counts.generated,
                    counts.distinct,
                    counts.queued,
                    counts.depth
                ),
                (15, 4, 0, 4)
            );
            let trace: Vec<_> = found
                .states
                .iter()
                .map(|row| found.store.int_of(row[0]))
                .collect();
            assert_eq!(trace, [0, 1, 2, 3]);
        }
    }

    #[test]
    fn replays_only_fingerprints_recorded_before_the_stop() {
        let mut seen = Visited::new(true, None, None, None);
        for (index, fp) in [19, 0, 23].into_iter().enumerate() {
            let slot = seen.find(fp).unwrap().unwrap_err();
            seen.insert(slot, fp, index as u32).unwrap();
        }
        let stopped = ReplayFingerprints {
            set: Some(ReplaySet::Local(Box::new(seen))),
            count: 2,
            extra: [Some(31), Some(37)],
        };
        for fp in [0, 19, 31, 37] {
            assert!(stopped.contains(fp).unwrap());
        }
        for fp in [23, 29] {
            assert!(!stopped.contains(fp).unwrap());
        }
    }

    #[test]
    fn keeps_the_high_bit_of_trace_parent_indices() {
        assert_eq!(parent_index(-1), None);
        assert_eq!(parent_index(0), Some(0));
        assert_eq!(parent_index(i32::MIN), Some(1 << 31));
        assert_eq!(parent_index(-2), Some(u32::MAX as usize - 1));
    }

    #[test]
    fn takes_only_tlc_failures_for_failures_tlc_reports() {
        assert!(is_engine_limit(
            "printing a value whose text depends on how TLC built it"
        ));
        assert!(is_engine_limit("unsupported: Print"));
        assert!(is_engine_limit("a power set too large to build"));
        assert!(!is_engine_limit("an assertion failed"));
        assert!(!is_engine_limit("a mistyped membership in Nat"));
        assert!(is_engine_limit("enumerated Nat"));
        assert!(!is_engine_limit(
            "a Json conversion of an unsupported physical input class"
        ));
        assert!(is_engine_limit(
            "a Json conversion whose physical input class was not retained"
        ));
        assert!(is_engine_limit(RECORD_COMPARED));
        assert!(is_replayed_limit(RECORD_COMPARED));
        assert!(!is_engine_limit(tla_values::store::INTERVAL_KEYS.0));
        assert!(!is_engine_limit(tla_values::store::RECORD_KEYS.0));
    }

    fn verified_states() -> States {
        States {
            width: 1,
            key_width: None,
            stores_keys: false,
            keeps_full_fingerprints: true,
            stores_fingerprints: true,
            releases_fingerprints: false,
            releases_ids: false,
            ids: Values::new(1, None),
            keys: Values::new(0, None),
            parents: Values::new(1, None),
            steps: Values::new(0, None),
            fingerprints: Values::new(1, None),
            set: Visited::new(true, None, None, None),
            shards: None,
            pending_puts: HashSet::new(),
            local_cache: None,
            replayed_block: None,
            order: vec![0],
            is_verified: true,
            collisions: 0,
            atom_answers: Mutex::new(Vec::new()),
        }
    }

    #[test]
    fn scalar_replay_puts_only_the_successors_of_a_completed_parent() {
        use crate::distributed::{Coordinator, serve_shard};
        std::thread::scope(|scope| {
            let server = Arc::new(
                Coordinator::listen_with_shards(("127.0.0.1", 0), vec![], Arc::new(|_| {}), 1)
                    .unwrap(),
            );
            let stream = std::net::TcpStream::connect(server.local_addr()).unwrap();
            scope.spawn(move || {
                serve_shard(stream, std::path::Path::new("."), "localhost", |_| {}).unwrap()
            });
            let mut states = verified_states();
            states.shards = Some(server.clone());
            let slot = states.put_initial(&[1], 11).unwrap().unwrap_err();
            Reached::add(&mut states, &[1], &[], 11, slot, -1, 0).unwrap();
            assert!(states.put_initial(&[1], 11).unwrap().is_ok());

            let slot = states.probe_successor(&[2], 22, 0).unwrap().unwrap_err();
            Reached::add(&mut states, &[2], &[], 22, slot, 0, 0).unwrap();
            assert!(states.probe_successor(&[2], 22, 0).unwrap().is_ok());
            assert!(states.probe_successor(&[3], 33, 0).unwrap().is_err());
            assert!(!server.contains_fingerprint(&[11], 22).unwrap());
            assert!(!server.contains_fingerprint(&[11], 33).unwrap());
            states.commit_parent(&server).unwrap();
            assert!(server.contains_fingerprint(&[11, 22], 22).unwrap());
            assert!(!server.contains_fingerprint(&[11, 22], 33).unwrap());
        });
    }

    #[test]
    fn counts_a_fingerprint_two_keys_share() {
        let mut states = verified_states();
        let Err(slot) = states.find(&[7], 42).unwrap() else {
            panic!("an empty set found a state");
        };
        states.add(&[7], &[], 42, slot, -1, 0).unwrap();
        let found = states.find(&[7], 42).unwrap().expect("a state found");
        assert_eq!(found, 0);
        assert_eq!(states.collisions, 0);
        assert_eq!(states.find(&[8], 42).unwrap(), Ok(found));
        assert_eq!(states.collisions, 1);
        assert!(states.find(&[8], 43).unwrap().is_err());
        assert_eq!(states.collisions, 1);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn compares_keys_after_fingerprints_have_spilled() {
        let directory =
            std::env::temp_dir().join(format!("tla-next-fps-verify-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let spill = SpillTo {
            directory: directory.clone(),
            states: Some(1),
        };
        let mut states = verified_states();
        states.set = Visited::new(true, None, Some(&spill), None);
        states.key_width = Some(1);
        states.stores_keys = true;
        states.keys = Values::new(1, Some(&spill));
        for id in 0..6 {
            let fp = u64::from(id);
            let slot = states.find(&[id], fp).unwrap().unwrap_err();
            states.add(&[id + 10], &[id], fp, slot, -1, 0).unwrap();
        }
        assert_eq!(states.find(&[2], 2).unwrap(), Ok(2));
        assert_eq!(states.collisions, 0);
        assert_eq!(states.find(&[20], 2).unwrap(), Ok(2));
        assert_eq!(states.collisions, 1);
        drop(states);
        std::fs::remove_dir(directory).unwrap();
    }

    #[test]
    fn finds_every_fingerprint_after_growing() {
        let mut states = verified_states();
        let fingerprint_of = |index: u32| u64::from(index).wrapping_mul(0x2545_f491_4f6c_dd1d);
        for index in 0..10_000u32 {
            let Err(slot) = states.find(&[index], fingerprint_of(index)).unwrap() else {
                panic!("a fingerprint found before it was added");
            };
            states
                .add(&[index], &[], fingerprint_of(index), slot, -1, 0)
                .unwrap();
        }
        for index in 0..10_000u32 {
            let slot = states
                .find(&[index], fingerprint_of(index))
                .unwrap()
                .expect("a fingerprint added");
            assert_eq!(slot, index);
        }
        assert_eq!(states.collisions, 0);
        assert_eq!(states.ids.row_count(), 10_000);
    }

    #[test]
    fn keeps_a_state_whose_fingerprint_is_zero() {
        let mut states = verified_states();
        let Err(slot) = states.find(&[5], 0).unwrap() else {
            panic!("an empty set found a state");
        };
        states.add(&[5], &[], 0, slot, -1, 0).unwrap();
        let Err(slot) = states.find(&[6], 1).unwrap() else {
            panic!("a fingerprint found before it was added");
        };
        states.add(&[6], &[], 1, slot, -1, 0).unwrap();
        let found = states
            .find(&[5], 0)
            .unwrap()
            .expect("the state whose fingerprint is 0");
        assert_eq!(found, 0);
        assert_eq!(states.collisions, 0);
        assert_eq!(states.set.memory.len, 1);
    }

    #[test]
    fn tells_the_states_of_a_thread_from_those_before_its_level_whatever_their_fingerprints() {
        let mut before = verified_states();
        for (state, fingerprint) in [(5, 0), (6, 1)] {
            let Err(slot) = before.find(&[state], fingerprint).unwrap() else {
                panic!("a fingerprint found before it was added");
            };
            before.add(&[state], &[], fingerprint, slot, -1, 0).unwrap();
        }
        let mut thread = Candidates::new(&before, None, usize::MAX);
        for (state, fingerprint, index) in [(5, 0, 0), (6, 1, 1)] {
            let slot = Reached::find(&mut thread, &[state], fingerprint)
                .unwrap()
                .expect("a state before");
            assert_eq!(slot, index);
        }
        let own = verified_states();
        let mut thread = Candidates::new(&own, None, usize::MAX);
        for (state, fingerprint) in [(7, 2), (8, 0)] {
            let Err(slot) = Reached::find(&mut thread, &[state], fingerprint).unwrap() else {
                panic!("a thread found a state before it reached it");
            };
            Reached::add(&mut thread, &[state], &[state], fingerprint, slot, 0, 0).unwrap();
        }
        for (state, fingerprint, index) in [(7, 2, 0), (8, 0, 1)] {
            let slot = Reached::find(&mut thread, &[state], fingerprint)
                .unwrap()
                .expect("a state found");
            assert_eq!(slot, index);
        }
        assert_eq!(thread.collisions, 0);
    }

    #[test]
    fn compares_the_key_when_it_isnt_the_state() {
        let mut states = verified_states();
        states.key_width = Some(1);
        states.stores_keys = true;
        states.keys = Values::new(1, None);
        let Err(slot) = states.find(&[70], 42).unwrap() else {
            panic!("an empty set found a state");
        };
        states.add(&[7], &[70], 42, slot, -1, 0).unwrap();
        assert!(states.find(&[70], 42).unwrap().is_ok());
        assert_eq!(states.collisions, 0);
        assert!(states.find(&[80], 42).unwrap().is_ok());
        assert_eq!(states.collisions, 1);
        assert_eq!(
            (states.ids.all(1).as_ref(), states.keys.all(1).as_ref()),
            (&[7][..], &[70][..])
        );
    }

    #[test]
    fn claims_each_fingerprint_for_one_thread() {
        let claims = Claims::new(64);
        let fingerprints: Vec<u64> = (1..=400u64)
            .map(|index| index.wrapping_mul(0x9e37_79b9_7f4a_7c15))
            .collect();
        let claimed: Vec<usize> = std::thread::scope(|scope| {
            let threads: Vec<_> = (0..4)
                .map(|_| {
                    scope.spawn(|| {
                        fingerprints
                            .iter()
                            .filter(|&&fingerprint| claims.claim(fingerprint))
                            .count()
                    })
                })
                .collect();
            threads
                .into_iter()
                .map(|thread| thread.join().expect("a thread that claims"))
                .collect()
        });
        assert_eq!(claimed.iter().sum::<usize>(), fingerprints.len());
        assert!(
            fingerprints
                .iter()
                .all(|&fingerprint| !claims.claim(fingerprint))
        );
        assert!(claims.claim(0) && claims.claim(0));
    }

    #[test]
    fn claims_for_every_thread_what_a_full_table_cant_place() {
        let claims = Claims::new(1);
        let capacity = claims.slots.len() as u64;
        let placed = (1..=capacity * 2)
            .filter(|&fingerprint| claims.claim(fingerprint))
            .count() as u64;
        assert!(placed > capacity);
        assert!(
            (1..=capacity * 2)
                .filter(|&fingerprint| !claims.claim(fingerprint))
                .count() as u64
                <= capacity
        );
    }

    fn lower_inline(source: &str, config: &str) -> Ir {
        lower_inline_with(source, config, false)
    }

    fn lower_inline_with(source: &str, config: &str, is_warning_enabled: bool) -> Ir {
        use tla_front::model::{ModelOptions, ModelSources, lower_front_ranking_of};
        let model = lower_front_ranking_of(
            &ModelSources {
                source,
                load_module: &|_| None,
                load_class: &|_| None,
            },
            config,
            &ModelOptions {
                libraries: &[],
                version: None,
                is_warning_enabled,
                is_spec_described: false,
                random_seed: 0,
                root_extendees: &[],
            },
            &|_, _, _| Vec::new(),
        )
        .expect("a valid model");
        tla_ir::decode(&model.ir).expect("an IR that decodes")
    }

    fn format_trace(violation: &Violation) -> Vec<Vec<String>> {
        violation
            .states
            .iter()
            .map(|row| {
                row.iter()
                    .map(|&id| tla_values::print::format_value(&violation.store, id).unwrap())
                    .collect()
            })
            .collect()
    }

    fn with_small_id_chunks<R>(rows: usize, f: impl FnOnce() -> R) -> R {
        struct Reset(Option<usize>);
        impl Drop for Reset {
            fn drop(&mut self) {
                TEST_ID_CHUNK_ROWS.with(|c| c.set(self.0));
            }
        }
        let prev = TEST_ID_CHUNK_ROWS.with(|c| c.replace(Some(rows)));
        let _guard = Reset(prev);
        f()
    }

    #[test]
    fn frontier_only_ids_reconstruct_exact_violation_and_deadlock_traces() {
        // Multi-step invariant violation with branching and constraints.
        let inv_ir = lower_inline(
            r"---- MODULE FrontierInv ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..5 /\ y = 0
Constraint == x <= 7 /\ y <= 7
Next ==
    \/ x < 7 /\ x' = x + 1 /\ y' = y
    \/ y < 7 /\ y' = y + 1 /\ x' = x
Inv == ~(x = 6 /\ y = 4)
====",
            "INIT Init\nNEXT Next\nCONSTRAINT Constraint\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        // Multi-step deadlock with partitioned Next (\E).
        let dl_ir = lower_inline(
            r"---- MODULE FrontierDeadlock ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..3 /\ y = 0
Next == \E d \in {1, 2, 3, 4} :
    \/ d = 1 /\ x < 5 /\ x' = x + 1 /\ y' = y
    \/ d = 2 /\ y < 5 /\ y' = y + 1 /\ x' = x
    \/ d = 3 /\ x < 4 /\ y < 4 /\ x' = x + 1 /\ y' = y + 1
    \/ d = 4 /\ x < 5 /\ x' = x /\ y' = y
====",
            "INIT Init\nNEXT Next\n",
        );
        // Parallel Init (>= 1024 raw initial states) followed by multi-step violation.
        let par_init_ir = lower_inline(
            r"---- MODULE FrontierParInit ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..1024 /\ y = 0
Constraint == x <= 40
Next == y < 6 /\ y' = y + 1 /\ x' = x
Inv == ~(x = 37 /\ y = 5)
====",
            "INIT Init\nNEXT Next\nCONSTRAINT Constraint\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        // SYMMETRY model violation with released prefix chunks.
        let sym_ir = lower_inline(
            r"---- MODULE FrontierSym ----
EXTENDS Naturals, TLC
CONSTANT Nodes
VARIABLES a, step
Sym == Permutations(Nodes)
Init == a \in Nodes /\ step = 0
Next ==
    \/ step < 6 /\ step' = step + 1 /\ a' \in Nodes
    \/ step < 6 /\ step' = step /\ a' \in Nodes
Inv == step < 5
====",
            "CONSTANT Nodes = {n1, n2, n3}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        // VIEW model violation with released prefix chunks.
        let view_ir = lower_inline(
            r"---- MODULE FrontierView ----
EXTENDS Naturals
VARIABLES x, y, z
View == <<x, y>>
Init == x \in 0..3 /\ y = 0 /\ z \in 0..2
Next ==
    \/ x < 8 /\ x' = x + 1 /\ y' = y /\ z' = (z + 1) % 3
    \/ y < 8 /\ y' = y + 1 /\ x' = x /\ z' = (z + 2) % 3
Inv == ~(x = 5 /\ y = 4)
====",
            "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );

        for (name, ir) in [
            ("invariant", &inv_ir),
            ("deadlock-partitioned", &dl_ir),
            ("parallel-init", &par_init_ir),
            ("symmetry", &sym_ir),
            ("view", &view_ir),
        ] {
            for threads in [1, 4] {
                let reference = crate::on_nesting_stack(|| {
                    search(
                        ir,
                        &Settings {
                            threads,
                            minimum_shared_level: 1,
                            is_violation_reported: true,
                            handoff_on_stop: true,
                            keeps_fingerprint_order: true,
                            ..Settings::default()
                        },
                        &mut Quiet,
                    )
                });
                let released = with_small_id_chunks(4, || {
                    crate::on_nesting_stack(|| {
                        search(
                            ir,
                            &Settings {
                                threads,
                                minimum_shared_level: 1,
                                is_violation_reported: true,
                                handoff_on_stop: false,
                                keeps_fingerprint_order: false,
                                ..Settings::default()
                            },
                            &mut Quiet,
                        )
                    })
                });
                let (
                    SearchOutcome::Stopped {
                        reason: ref_reason,
                        violation: Some(ref_v),
                        ..
                    },
                    SearchOutcome::Stopped {
                        reason: rel_reason,
                        violation: Some(rel_v),
                        ..
                    },
                ) = (reference, released)
                else {
                    panic!("{name} ({threads}w): expected violation");
                };
                assert_eq!(rel_reason, ref_reason, "{name} ({threads}w)");
                assert_eq!(
                    format_trace(&rel_v),
                    format_trace(&ref_v),
                    "{name} ({threads}w) trace"
                );
                assert_eq!(rel_v.labels, ref_v.labels, "{name} ({threads}w) labels");
                assert_eq!(
                    (
                        rel_v.counts.generated,
                        rel_v.counts.distinct,
                        rel_v.counts.queued,
                        rel_v.counts.depth
                    ),
                    (
                        ref_v.counts.generated,
                        ref_v.counts.distinct,
                        ref_v.counts.queued,
                        ref_v.counts.depth
                    ),
                    "{name} ({threads}w) counts"
                );
            }
        }
    }

    #[derive(Default)]
    struct Warnings(Vec<crate::RuntimeWarning>);

    impl Reporter for Warnings {
        fn initial_states_started(&mut self) {}
        fn initial_states_progress(&mut self, _count: u64) {}
        fn initial_states(&mut self, _generated: u64, _distinct: u64) {}
        fn progress(&mut self, _generated: u64, _distinct: u64, _queued: u64, _depth: u64) {}
        fn print(&mut self, _store: &Store, _prints: &Prints) {}
        fn warning(&mut self, warning: &crate::RuntimeWarning) {
            self.0.push(warning.clone());
        }
    }

    // Each of the steps rebuilt for the trace warns again as it is replayed, which TLC's own
    // search did once.
    #[test]
    fn released_states_that_warned_rebuild_the_trace_without_warning_again() {
        let ir = lower_inline_with(
            r"---- MODULE FrontierWarning ----
EXTENDS Naturals
VARIABLES x, y, f
Init == x \in 0..3 /\ y = 0 /\ f = [i \in 1..2 |-> 0]
Next ==
    \/ x < 8 /\ x' = x + 1 /\ y' = y /\ f' = [f EXCEPT ![x + 1] = y]
    \/ y < 8 /\ y' = y + 1 /\ x' = x /\ f' = [f EXCEPT ![(x % 2) + 1] = y]
Inv == ~(x = 5 /\ y = 4)
====",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            true,
        );
        for threads in [1, 4] {
            let run = |is_kept: bool| {
                let mut warnings = Warnings::default();
                let outcome = with_small_id_chunks(4, || {
                    crate::on_nesting_stack(|| {
                        search(
                            &ir,
                            &Settings {
                                threads,
                                minimum_shared_level: 1,
                                is_violation_reported: true,
                                handoff_on_stop: is_kept,
                                ..Settings::default()
                            },
                            &mut warnings,
                        )
                    })
                });
                let SearchOutcome::Stopped {
                    violation: Some(violation),
                    ..
                } = outcome
                else {
                    panic!("{threads} threads: expected a violation");
                };
                let counts = &violation.counts;
                (
                    format_trace(&violation),
                    [
                        counts.generated,
                        counts.distinct,
                        counts.queued,
                        counts.depth,
                    ],
                    warnings.0,
                )
            };
            let kept = run(true);
            assert!(!kept.2.is_empty());
            assert_eq!(run(false), kept, "{threads} threads");
        }
    }

    // Without a checkpoint, a stopped model with temporal properties answers the liveness checker's
    // atoms once, and off the steps the search took but for the state it stopped in: it must report
    // what the search that hands one over does, which evaluates each atom first, and checks it.
    #[test]
    fn stops_with_temporal_properties_alike_with_and_without_a_checkpoint() {
        let spec = r#"---- MODULE Handoff ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Up == x < 5 /\ x' = x + 1 /\ y' = y
Side == y < 5 /\ y' = y + 1 /\ x' = x
Down == x = 5 /\ y < 4 /\ x' = 0 /\ y' = y
Bad == x = 4 /\ y = 3 /\ x' = {} + 1 /\ y' = y
Next == Up \/ Side \/ Down
Fails == Next \/ Bad
Fair == WF_<<x, y>>(Up) /\ SF_<<x, y>>(Down)
Spec == Init /\ [][Next]_<<x, y>> /\ Fair
Failing == Init /\ [][Fails]_<<x, y>> /\ Fair /\ WF_<<x, y>>(Fails)
Holds == <>(x = 5) /\ ([]<><<Side>>_<<x, y>> => <>(y = 5))
Never == [](x = 3 => <>(y = 5 /\ x = 0))
Inv == ~(x = 4 /\ y = 3)
===="#;
        for (name, config) in [
            (
                "invariant",
                "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Holds\n",
            ),
            ("deadlock", "SPECIFICATION Spec\nPROPERTY Holds\n"),
            ("failure", "SPECIFICATION Failing\nPROPERTY Holds\n"),
            (
                "lasso",
                "SPECIFICATION Spec\nPROPERTY Never\nCHECK_DEADLOCK FALSE\n",
            ),
        ] {
            let ir = lower_inline(spec, config);
            for threads in [1, 4] {
                let [handed, kept] = [true, false].map(|handoff_on_stop| {
                    let settings = Settings {
                        threads,
                        minimum_shared_level: 1,
                        is_violation_reported: true,
                        is_live_checked: handoff_on_stop,
                        handoff_on_stop,
                        ..Settings::default()
                    };
                    let (reason, checkpoint, violation) =
                        match crate::on_nesting_stack(|| search(&ir, &settings, &mut Quiet)) {
                            SearchOutcome::Stopped {
                                reason,
                                checkpoint,
                                violation: Some(violation),
                                ..
                            } => (reason, checkpoint, violation),
                            SearchOutcome::Complete {
                                checkpoint,
                                violation: Some(violation),
                                ..
                            } => (String::new(), checkpoint, violation),
                            _ => panic!("{name} ({threads}w): no violation"),
                        };
                    assert_eq!(checkpoint.is_some(), handoff_on_stop, "{name}");
                    (
                        reason,
                        std::mem::discriminant(&violation.kind),
                        format_trace(&violation),
                        violation.labels.clone(),
                        violation.counts.generated,
                        violation.counts.distinct,
                        violation.counts.queued,
                    )
                });
                assert_eq!(kept, handed, "{name} ({threads}w)");
            }
        }
    }

    // The third state's tableau node accepts every behavior, where TLC's search stops: a search of
    // more states than the first look waits for reports what one that ends before it does.
    #[test]
    fn stops_at_an_accepting_node_whatever_lies_past_it() {
        let ir = |limit: &str| {
            lower_inline(
                &format!(
                    "---- MODULE Accepting ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 1\n\
                     Next == x' = {limit}\nSpec == Init /\\ [][Next]_x\n\
                     Stable == [](x > 1 => [](x > 2))\n===="
                ),
                "SPECIFICATION Spec\nPROPERTY Stable\n",
            )
        };
        let settings = Settings {
            is_violation_reported: true,
            handoff_on_stop: false,
            ..Settings::default()
        };
        let [small, large, endless] = [
            "IF x < 9 THEN x + 1 ELSE x",
            "IF x < 9000 THEN x + 1 ELSE x",
            "x + 1",
        ]
        .map(|limit| {
            let ir = ir(limit);
            let (reason, violation) =
                match crate::on_nesting_stack(|| search(&ir, &settings, &mut Quiet)) {
                    SearchOutcome::Stopped {
                        reason,
                        violation: Some(violation),
                        ..
                    } => (Some(reason), violation),
                    SearchOutcome::Complete {
                        violation: Some(violation),
                        ..
                    } => (None, violation),
                    _ => panic!("{limit}: no violation"),
                };
            let counts = &violation.counts;
            let ViolationKind::Accepted { violated } = &violation.kind else {
                panic!("{limit}: another violation");
            };
            (
                reason,
                (
                    violated.clone(),
                    format_trace(&violation),
                    counts.generated,
                    counts.distinct,
                    counts.queued,
                    counts.depth,
                ),
            )
        });
        assert_eq!(small.0, None);
        assert_eq!(large, (Some(ACCEPTED_EARLY.to_string()), small.1.clone()));
        assert_eq!(endless, (Some(ACCEPTED_EARLY.to_string()), small.1));
    }

    #[test]
    fn looks_for_an_accepting_node_between_shared_levels() {
        let ir = lower_inline(
            r"---- MODULE Wide ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 1 /\ y \in 0..99
Next == x' = x + 1 /\ y' = y
Spec == Init /\ [][Next]_<<x, y>>
Stable == [](x > 1 => [](x > 2))
====",
            "SPECIFICATION Spec\nPROPERTY Stable\n",
        );
        let [one, four] = [1, 4].map(|threads| {
            let settings = Settings {
                threads,
                minimum_shared_level: 1,
                is_violation_reported: true,
                handoff_on_stop: false,
                ..Settings::default()
            };
            let outcome = crate::on_nesting_stack(|| search(&ir, &settings, &mut Quiet));
            let SearchOutcome::Stopped {
                reason,
                violation: Some(violation),
                ..
            } = outcome
            else {
                panic!("{threads} threads: no violation");
            };
            assert_eq!(reason, ACCEPTED_EARLY);
            (format_trace(&violation), violation.counts.distinct)
        });
        assert_eq!(four, one);
    }

    // An atom that reads the search answers a state otherwise once the search went on, so the
    // search doesn't look for an accepting node before it ends.
    #[test]
    fn looks_for_no_accepting_node_early_where_an_atom_reads_the_search() {
        for read in ["generated", "level", "distinct"] {
            let ir = lower_inline(
                &format!(
                    "---- MODULE Reading ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
                     Next == x' = x + 1\nSpec == Init /\\ [][Next]_x\n\
                     Read == [](TLCGet(\"{read}\") > 3 => [](x > 50))\nInv == x < 6000\n===="
                ),
                "SPECIFICATION Spec\nPROPERTY Read\nINVARIANT Inv\n",
            );
            let settings = Settings {
                is_violation_reported: true,
                handoff_on_stop: false,
                ..Settings::default()
            };
            let outcome = crate::on_nesting_stack(|| search(&ir, &settings, &mut Quiet));
            let SearchOutcome::Stopped { reason, .. } = outcome else {
                panic!("{read}: a search past the invariant");
            };
            assert_ne!(reason, ACCEPTED_EARLY, "{read}");
        }
    }

    #[test]
    fn drops_unused_keys_on_symmetry_and_view_models_and_matches_fingerprints() {
        let sym_ir = lower_inline(
            r"---- MODULE DropKeysSym ----
EXTENDS Naturals, TLC
CONSTANT Nodes
VARIABLES a, b
Sym == Permutations(Nodes)
Init == a \in Nodes /\ b = 0
Next == b < 3 /\ b' = b + 1 /\ a' \in Nodes
====",
            "CONSTANT Nodes = {n1, n2, n3}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        let view_ir = lower_inline(
            r"---- MODULE DropKeysView ----
EXTENDS Naturals
VARIABLES x, y
View == x
Init == x \in 0..5 /\ y \in 0..5
Next == x < 6 /\ x' = x + 1 /\ y' = (y + 1) % 6
====",
            "INIT Init\nNEXT Next\nVIEW View\nCHECK_DEADLOCK FALSE\n",
        );
        for (name, ir) in [("symmetry", &sym_ir), ("view", &view_ir)] {
            // Confirm States skips key storage when unverified and handoff_on_stop is false.
            let mut store = ranked_store(ir);
            let mut compiler = search_compiler(ir, &mut store, &Settings::default());
            let context = EngineContext::build(&mut compiler, ir).unwrap();
            let lean = Settings {
                handoff_on_stop: false,
                keeps_fingerprint_order: false,
                ..Settings::default()
            };
            let is_sym = name == "symmetry";
            let mut states = States::new(ir, &context, &lean, is_sym, None, false, true);
            assert!(states.key_width.is_some());
            assert!(!states.stores_keys);
            assert!(!states.stores_fingerprints);
            states.push(&[0, 1], &[0, 1], 123, -1, 0);
            assert_eq!(states.keys.row_count(), 0);
            assert_eq!(states.keys.resident_chunks(), 0);
            assert_eq!(states.fingerprints.row_count(), 0);
            assert_eq!(states.fingerprints.resident_chunks(), 0);

            // Compare complete search results (1w and 4w) with ordered vs unordered fingerprints.
            for threads in [1, 4] {
                let ordered = crate::on_nesting_stack(|| {
                    search(
                        ir,
                        &Settings {
                            threads,
                            minimum_shared_level: 1,
                            handoff_on_stop: true,
                            keeps_fingerprint_order: true,
                            ..Settings::default()
                        },
                        &mut Quiet,
                    )
                });
                let unordered = with_small_id_chunks(4, || {
                    crate::on_nesting_stack(|| {
                        search(
                            ir,
                            &Settings {
                                threads,
                                minimum_shared_level: 1,
                                handoff_on_stop: false,
                                keeps_fingerprint_order: false,
                                ..Settings::default()
                            },
                            &mut Quiet,
                        )
                    })
                });
                let (
                    SearchOutcome::Complete {
                        counts: oc,
                        fingerprints: of,
                        ..
                    },
                    SearchOutcome::Complete {
                        counts: uc,
                        fingerprints: uf,
                        ..
                    },
                ) = (ordered, unordered)
                else {
                    panic!("{name} ({threads}w): expected complete search");
                };
                assert_eq!(uc, oc, "{name} ({threads}w) counts");
                assert_eq!(uf.len(), of.len(), "{name} ({threads}w) fp len");
                let mut o_sorted = Vec::new();
                of.visit_sorted(|fp| {
                    o_sorted.push(fp);
                    Ok(())
                })
                .unwrap();
                let mut u_sorted = Vec::new();
                uf.visit_sorted(|fp| {
                    u_sorted.push(fp);
                    Ok(())
                })
                .unwrap();
                assert_eq!(u_sorted, o_sorted, "{name} ({threads}w) sorted fps");
            }
        }

        // Unkeyed models keep frontier-only fingerprints (released after expansion) when
        // keeps_fingerprint_order is false so incremental set_parent stays fast without retaining
        // all fingerprints.
        let unkeyed_ir = lower_inline(
            r"---- MODULE FrontierFp ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 10 /\ x' = x + 1
====",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        let mut store = ranked_store(&unkeyed_ir);
        let mut compiler = search_compiler(&unkeyed_ir, &mut store, &Settings::default());
        let context = EngineContext::build(&mut compiler, &unkeyed_ir).unwrap();
        let lean = Settings {
            handoff_on_stop: false,
            keeps_fingerprint_order: false,
            ..Settings::default()
        };
        let states = States::new(&unkeyed_ir, &context, &lean, false, None, false, true);
        assert!(states.key_width.is_none());
        assert!(!states.keeps_full_fingerprints);
        assert!(states.stores_fingerprints);
        assert!(states.releases_fingerprints);
    }
}
