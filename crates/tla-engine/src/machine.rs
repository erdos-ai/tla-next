use std::cell::Cell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use tla_ir::NodeId;
pub use tla_ir::RuntimeWarning;
use tla_values::fingerprint::{Fingerprints, Polynomial};
use tla_values::print::Construction;
use tla_values::store::{EMPTY_SET, Extent, KIND_MODEL, Outcome, ShapeJoin};
use tla_values::{Bail, Id, Store};

use crate::compile::Lambda;
use crate::compile::MAXIMUM_MEMO_WIDTH;
use crate::compile::lazy::Lazy;
use crate::memo::{EMPTY, EPOCH_KEYS, EpochCache, MemoTable, ReadEntry, ReadTable};
use tla_values::random::JavaRandom;

/// A compiled expression: its value, or where TLC would fail, or the engine hands over.
pub type Eval = Arc<dyn Fn(&mut Machine<'_>) -> Outcome<Id> + Send + Sync>;
/// A membership test that builds its set only when it must.
pub type Member = Arc<dyn Fn(&mut Machine<'_>, Id) -> Outcome<bool> + Send + Sync>;
/// What TLC evaluates to make a set's value, evaluated without building the set.
pub type Parts = Arc<dyn Fn(&mut Machine<'_>) -> Outcome<()> + Send + Sync>;
/// What a walk of an action does with each state it completes.
pub type Continue<'c> = dyn FnMut(&mut Machine<'_>) -> Outcome<()> + 'c;
/// A walk of the initial predicate or of an action, in TLC's order, calling its continuation once
/// for each state it completes (`Step` in `action.ts`).
pub type Step = Arc<dyn Fn(&mut Machine<'_>, &mut Continue<'_>) -> Outcome<()> + Send + Sync>;

/// What the search hands the interpreter's printer, in order: what Print or PrintT printed, or a
/// count of initial states, which waits with what was printed before it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Printed {
    Values(Prints),
    InitialStates(u64),
    /// The base expression of an EXCEPT whose selected path does not exist.
    Warning(RuntimeWarning),
}

/// What TLC's workers printed, with several of them: where one printed as another may have
/// (`Machine::is_print_raced`), the order of what they print changes from run to run, unless
/// they all print the same.
#[derive(Clone, Debug, Default)]
pub struct WorkerPrints {
    /// The first thing a worker printed.
    pub first: Option<Prints>,
    /// Whether a worker printed something else since.
    pub is_mixed: bool,
    /// Whether a worker printed as another may have.
    pub is_raced: bool,
}

pub(crate) const TRACE_UNKEPT: &str = "TLCExt's Trace, the behavior the engine doesn't keep";
/// TLCExt's Trace of a state the initial predicate hasn't assigned every variable of, which TLC
/// fails at (`TLCExt.getTrace`).
pub(crate) const TRACE_OF_INCOMPLETE_STATE: &str = "Trace of a state not completely specified";
/// TLCExt's Trace where TLC's rebuild of the trace evaluates again an initial predicate or a
/// next-state relation that may print, draw or set a register, which the engine doesn't, or read
/// what changes as the search goes, as TLCGet's counts, where TLC may rebuild other states or
/// fail to find them.
const TRACE_REBUILT_WITH_EFFECTS: &str =
    "TLCExt's Trace, whose rebuild evaluates again what may have an effect or change";
/// What a search stops with once its machines evaluated as many bodies of recursive definitions
/// as TLA_NEXT_TEST_EVALUATIONS allows.
pub const EVALUATIONS_SPENT: &str = "stopped where TLA_NEXT_TEST_EVALUATIONS asked";

/// What TLCGet reads of TLC's simulation (`Simulator.getStatistics`, `TLCGetSet`'s ACTION), as the
/// simulation sets it: TLC's main thread once it has started, and its one worker.
#[derive(Clone, Debug, Default)]
pub struct SimulationRun {
    /// Whether TLC's simulator runs: as TLC starts, before it makes its simulator, TLCGet of the
    /// run fails, and the engine leaves it.
    pub is_running: bool,
    /// Whether the machine simulates (`-simulate`), from TLC's start: TLC's main thread then has
    /// no model checker, whose empty trace TLCGet("diameter") reads as 1 in the assumptions.
    pub is_simulated: bool,
    /// Whether the simulation has no end (`-simulate` without `num=`). Each trace's count, which
    /// TLCGet("diameter") and TLCGet("stats") read, would then make a new integer the store keeps
    /// for good, where TLC's simulator runs in constant memory: the engine declines a read of
    /// either as the worker runs.
    pub is_endless: bool,
    /// The record of the action that made the state TLC evaluates in (`TLCState.getAction`), or
    /// none where the engine doesn't know it.
    pub action: Option<Id>,
    /// The action of the state the walk expands, kept while TLC checks a successor of it.
    pub expanding_action: Option<Id>,
    /// The positions in the model's actions of the steps that lead to that state.
    pub steps: Vec<u32>,
    /// The traces TLC started, and the states it generated.
    pub traces: u64,
    pub generated: u64,
    /// TLC's packed mean and squared deviations of the lengths of the traces it finished.
    pub lengths: i64,
    /// The name of each of the model's actions, as the store holds it.
    pub action_names: Vec<Id>,
    /// When TLC's simulator started, which TLCGet("stats").duration counts the seconds from.
    pub started: Option<crate::clock::Instant>,
}

/// What one Print or PrintT printed: the values, and in the native checker TLC's text of each,
/// which the compiler knows where the store forgets how TLC built a value the spec writes there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Prints {
    pub values: Vec<Id>,
    /// TLC's text of each value, before TLC's pretty-printer breaks its lines; `None` where the
    /// engine doesn't know one, or isn't the native checker.
    pub texts: Option<Vec<Vec<u16>>>,
    /// Whether this is the prompt TLCSet("pause", TRUE) prints, after which TLC reads a byte of
    /// its standard input (`System.in.read`) before it goes on.
    pub is_pause_prompt: bool,
}

impl Prints {
    /// A startup PrintT whose argument the engine can't compute, but the trace evaluator can,
    /// which words it as TLC prints it: it holds no value (a Print or PrintT holds at least one).
    pub fn unworded() -> Prints {
        Prints {
            values: Vec::new(),
            texts: None,
            is_pause_prompt: false,
        }
    }

    /// Whether this is the print `Prints::unworded` makes, which only the trace evaluator words.
    pub fn is_unworded(&self) -> bool {
        self.values.is_empty() && self.texts.is_none()
    }
}

/// A variable that has no value yet, -1 in the TypeScript registers.
pub const UNASSIGNED: Id = u32::MAX;

/// What a constant definition's once slot holds where the definition failed as TLC started, which
/// TLC keeps no value of and evaluates again at each use (`Machine::constant_once`).
pub(crate) const RETRIED_ONCE: Id = u32::MAX - 1;

const PASSED_WINDOW: u32 = 4;

const MAXIMUM_RECURSION: u32 = if cfg!(target_arch = "wasm32") {
    1_000
} else {
    3_000
};

/// Why the engine as WebAssembly stops at that bound, for which the library throws
/// `WebAssemblyStackError` (`src/library-check.ts`).
pub const WEBASSEMBLY_TOO_DEEP: &str = "recursion deeper than WebAssembly's stack holds";

/// Why the engine stops at that bound, which the evaluator of failures evaluates again: TLC
/// overflows its stack where the recursion never ends.
pub(crate) const TOO_DEEP: &str = if cfg!(target_arch = "wasm32") {
    WEBASSEMBLY_TOO_DEEP
} else {
    "recursion too deep"
};

const NO_EVALUATION: u64 = u64::MAX;

/// An evaluation, by its number, and how many times a register had changed as it began.
#[derive(Clone, Copy, Default)]
struct Evaluation {
    number: u64,
    begun_at: u64,
}

impl Evaluation {
    const NONE: Evaluation = Evaluation {
        number: NO_EVALUATION,
        begun_at: 0,
    };
}

const REGISTER_CHANGED: &str =
    "unsupported: a recursion that reads a register, evaluated again after the register changed";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Key {
    Current(u32),
    Next(u32),
    Slot(u32),
}

pub(crate) const BINDING_KEYS: usize = 6;

pub(crate) struct BoundName {
    pub keys: Box<[Key]>,
    pub inner: Eval,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ThroughKey {
    Read(Key),
    /// A name bound once, with whether to compute it where its value isn't known.
    Binding(u32, bool),
}

const UNKEYED: Id = EMPTY - 1;

/// The heights as one number, different for any others of as many names, or none where they are
/// too high for one the store holds from its start.
fn pack_heights(heights: impl Iterator<Item = u32> + Clone) -> Option<i64> {
    let radix = match heights.clone().count() {
        1 => 4096,
        2 => 64,
        3 => 16,
        4 => 8,
        _ => 5,
    };
    let mut heights = heights;
    heights.try_fold(0, |packed, height| {
        (height < radix).then(|| packed * i64::from(radix) + i64::from(height))
    })
}

/// What stands in a key for a name left unread: any id every store holds, as the key also holds
/// which names are (`order_key`).
const UNREAD: Id = EMPTY_SET;

/// The key of a table of the order an expression reads its names in: the values of those read, and
/// which are left, as bits by their places. A name may have any value, `UNREAD` too.
fn order_key(read: &[Id], unread: u32) -> [Id; MAXIMUM_MEMO_WIDTH + 1] {
    let mut key = [UNREAD; MAXIMUM_MEMO_WIDTH + 1];
    key[..read.len()].copy_from_slice(read);
    key[read.len()] = unread;
    key
}

#[derive(Clone)]
pub(crate) struct BoundValue {
    read: [Id; BINDING_KEYS],
    value: Id,
    height: u32,
    /// When the value was kept, counting the values kept of every name.
    kept_at: u64,
}

impl Default for BoundValue {
    fn default() -> BoundValue {
        BoundValue {
            read: [EMPTY; BINDING_KEYS],
            value: EMPTY,
            height: 0,
            kept_at: 0,
        }
    }
}

/// What a recursive definition reads of TLC's registers.
pub(crate) struct RegisterReads {
    /// The registers it reads, or none where it may read any.
    pub keys: Option<Box<[RegisterKey]>>,
    /// Whether it may read what TLCGet tells of the run, which changes as the search goes.
    pub tells_run: bool,
    /// Whether TLC may keep what evaluates it from its start on: it reads the registers only
    /// through an operator passed to another, where `getLevelBound` doesn't look.
    pub may_be_kept: bool,
}

/// Where TLC keeps a register's value: under a natural number, or under a name that starts with
/// "s:".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RegisterKey {
    Numbered(usize),
    Named(Id),
}

pub(crate) struct Recursive {
    pub body: Eval,
    pub table: Option<usize>,
    /// The definition's position in `Machine::read_tables`, with what it reads, where it reads
    /// a register: it then has no memo table.
    pub reads: Option<(usize, RegisterReads)>,
    pub keys: Vec<Key>,
    /// The slots the body binds, which a call inside it would overwrite.
    pub slot_start: u32,
    pub slot_end: u32,
    /// For a function: whether an argument is in its domain.
    pub domain: Option<Member>,
}

/// How the engine makes TLCExt's Trace: the shape of a state's record and the variable of each
/// of its fields, and whether TLC's rebuild of the trace, which evaluates the initial predicate
/// and the next-state relation again (`getTraceInfo`), may find other states or have an effect in
/// each (`Compiler::may_change_again`).
pub(crate) struct TraceRecord {
    pub(crate) shape: tla_values::store::RecordShape,
    pub(crate) order: Vec<usize>,
    pub(crate) is_init_effectful: bool,
    pub(crate) is_next_effectful: bool,
}

/// What a compiled program needs besides its closures.
#[derive(Default)]
pub struct Program {
    pub(crate) next_partition: Option<crate::compile::WalkPartition>,
    pub(crate) reads_tuple_class: bool,
    // Whether evaluation differs before and after the initial predicate completes its first state.
    pub(crate) reads_initial_phase: bool,
    pub(crate) debugger: Option<Arc<dyn crate::debug::Observer>>,
    pub(crate) debug_constants: Vec<(String, Id)>,
    pub(crate) debug_startup_names: Vec<String>,
    pub(crate) width: usize,
    pub(crate) trace_record: Option<TraceRecord>,
    pub(crate) slot_count: usize,
    pub(crate) memo_tables: Vec<(usize, bool)>,
    pub(crate) read_table_count: usize,
    pub(crate) epoch_count: usize,
    pub(crate) once_count: usize,
    pub(crate) round_count: usize,
    pub(crate) recursives: Vec<Option<Recursive>>,
    pub(crate) bindings: Vec<BoundName>,
    pub(crate) constructions: Vec<Box<[NodeId]>>,
    pub(crate) is_epoch_checked: bool,
    /// What TLC seeds the generator its startup and initial states draw from with, and what a
    /// state's fingerprint is xored with to seed the draws of its expansion.
    pub(crate) random_seed: u64,
    /// The index in FP64.Polys of the polynomial TLC fingerprints with.
    pub(crate) fingerprint_index: usize,
    pub(crate) evaluation_budget: Option<u64>,
    pub(crate) evaluations: AtomicU64,
    /// Whether a machine enumerated a set of functions, records or tuples TLC keeps lazy and
    /// prints by its parts (`Lazy::check_printed`), whose enumeration the store holds and would
    /// print instead.
    pub(crate) is_collapsed: AtomicBool,
    pub(crate) delegated: Vec<(NodeId, Arc<OnceLock<bool>>)>,
    /// How many workers TLC runs, whose threads share the system properties TLCSet sets in
    /// whatever order they race to them.
    pub(crate) workers: usize,
    pub(crate) reads_config: bool,
    pub(crate) pass_count: usize,
    /// How many field reads keep a hint of where their key was last found.
    pub(crate) hint_count: usize,
}

impl Program {
    pub(crate) fn is_evaluation_budget_spent(&self) -> bool {
        self.evaluation_budget
            .is_some_and(|budget| self.evaluations.load(Ordering::Relaxed) > budget)
    }

    /// Whether a value the store holds may print otherwise than TLC prints it: an enumeration of
    /// a set TLC prints by its parts (`Program::is_collapsed`).
    pub(crate) fn holds_collapsed(&self) -> bool {
        self.is_collapsed.load(Ordering::Relaxed)
    }

    pub(crate) fn polynomial(&self) -> &'static Polynomial {
        Polynomial::get(self.fingerprint_index)
    }
}

/// The statistics of one memo table, as `getMemoStatistics` gives them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemoStatistics {
    pub width: usize,
    pub size: usize,
    pub lookups: u64,
    pub hits: u64,
    pub is_enabled: bool,
}

#[derive(Clone)]
pub(crate) struct DeferredCall {
    pub evaluate: Eval,
    pub locals: Vec<Id>,
    pub current: Vec<Id>,
    pub next: Vec<Id>,
}

pub struct Machine<'p> {
    pub(crate) debug_constants: Vec<(String, Id)>,
    pub(crate) debug_disabled: bool,
    pub(crate) debug_node: Option<NodeId>,
    pub(crate) debug_exception: bool,
    pub store: Store,
    pub(crate) cur: Vec<Id>,
    pub(crate) next: Vec<Id>,
    pub(crate) locals: Vec<Id>,
    pub(crate) stack: Vec<Id>,
    pub(crate) epoch: u64,
    epoch_count: u64,
    pub(crate) program: &'p Program,
    pub(crate) tables: Vec<MemoTable>,
    /// The table beside each table keyed by names bound once that `lookup_deep` made, by the
    /// position of the one in `tables`, or 0 where it made none.
    deep_tables: Vec<usize>,
    read_tables: Vec<ReadTable>,
    /// The evaluation of a predicate, or of the actions from a state, that runs, and the one it
    /// is within, or `NO_EVALUATION`: TLC has kept no value from before it, but of a constant.
    evaluation: (Evaluation, Evaluation),
    evaluations: u64,
    pub(crate) epochs: Vec<EpochCache>,
    /// The table beside each table keyed by names bound once that `read_in_order` made, by the
    /// position of the one in `tables`, or 0 where it made none.
    order_tables: Vec<usize>,
    bindings: Vec<BoundValue>,
    kept_count: u64,
    pub(crate) onces: Vec<Id>,
    pub(crate) deep_onces: Vec<(Id, u32)>,
    pub(crate) rounds: Vec<u64>,
    settled_rounds: Vec<bool>,
    unsettled_passes: u64,
    pub(crate) parts_round: u64,
    parts_rounds: u64,
    pub(crate) depth: u32,
    recursion_limit: u32,
    reach: u32,
    pub(crate) assigned: u32,
    /// Whether a step took TLC's shortcut past a conjunct it would otherwise walk
    /// (`shortcuts.isPastWalk`).
    pub is_past_walk: bool,
    /// The join of the shapes of the values each walk assigned to each variable, kept only where
    /// an action atom is answered from the steps (`live.rs`): no comparison of TLC's predicate
    /// evaluation of the next-state relation fails where every variable's join is comparable.
    pub assigned_shapes: Option<Vec<ShapeJoin>>,
    /// Whether a walk, where the machine keeps the shapes, enumerated for `x' \in S` a set whose
    /// membership TLC may test against values the walk never assigned: an empty one, as
    /// `[a : {}]`, which still tests the value's kind, or one that drops elements, as a filter
    /// does. Then the shapes the walks joined don't cover TLC's predicate evaluation.
    pub is_membership_unsafe: bool,
    pub(crate) piece_bits: u64,
    pub(crate) spare_states: Vec<Vec<Id>>,
    /// What was printed since the search last handed it on (`tlc.output`).
    pub output: Vec<Printed>,
    pub(crate) existing_serialize_file: Option<(NodeId, String)>,
    pub(crate) deferred: Option<DeferredCall>,
    pub(crate) random: JavaRandom,
    pub(crate) startup_random: u64,
    pub(crate) startup_values: Option<Vec<Id>>,
    pub(crate) keeping_lazy_function_value: bool,
    /// The functions an application read with KeepLazy from an argument or a LET definition
    /// whose constructor holds records TLC may print as written (`names_argument_with_written_records`).
    pub(crate) last_kept_lazy_record: Id,
    pub(crate) kept_lazy_records: std::collections::HashSet<
        Id,
        std::hash::BuildHasherDefault<crate::symmetry::IntegerHasher>,
    >,
    /// Where the function of an application may be the value of a function constructor, the
    /// bodies of those constructors, by their number in `Program::constructions`, until one of
    /// them takes it (`Tool`'s OPCODE_fa evaluates it with KeepLazy).
    pub(crate) applying_construction: Option<u32>,
    /// The function a constructor kept lazy where building it failed, which no cache keeps:
    /// TLC builds it again, at once, where it isn't applied.
    pub(crate) kept_lazy_function: Id,
    /// How many times a startup definition that failed as TLC started has been evaluated again
    /// at a use (`constant_once`), which a read of a name TLC binds to a `LazyValue` counts.
    pub(crate) retried_reads: u32,
    pub(crate) guarding_function_body_warnings: bool,
    /// Warnings an atom's caller cannot place in TLC's output must stop its evaluation.
    pub(crate) guarding_atom_warnings: bool,
    pub(crate) collecting_atom_warnings: bool,
    /// Whether the atoms are answered as where nothing warns, and stop once one would.
    pub(crate) watching_atom_warnings: bool,
    /// Whether an atom would have warned where its warnings weren't collected.
    pub(crate) has_atom_warned: bool,
    /// TLC's registers, which TLCSet sets and TLCGet reads.
    pub registers: Registers,
    /// What TLCGet reads of TLC's simulation as it runs, where the machine simulates.
    pub simulation: SimulationRun,
    /// Whether TLC has seen the successor whose action constraints the search checks, which
    /// PickSuccessor reads; None elsewhere.
    pub(crate) is_successor_seen: Option<bool>,
    /// Whether, with several workers, another of TLC's workers may print as this one does: TLC's
    /// queue holds a state other than the one being expanded, which another worker takes and
    /// expands as this one goes on (`StateQueue.sDequeue`), so the order of what they print
    /// changes from run to run.
    pub(crate) is_print_raced: bool,
    pub(crate) is_worker_evaluating: bool,
    pub(crate) declined_worker_print: bool,
    pub(crate) worker_prints: WorkerPrints,
    pub(crate) tlc_caches: HashMap<(NodeId, u64), Id>,
    pub(crate) fingerprints: Fingerprints,
    pub(crate) lazy_functions: Vec<Lambda>,
    /// For each variable the walk assigned a set TLC may stream an element of twice: the value
    /// assigned, and the set as TLC built it, or None where the engine has no reference of it.
    /// TLC binds the set as built until it fingerprints the state the walk completes, which
    /// caches it as its normalized set (`Tool.getInitStates`, `Tool.getNextStates`).
    pub(crate) held: Vec<Option<(Id, Option<Lazy>)>>,
    /// Whether the search walks the initial predicate and it has completed no state yet, before
    /// which TLC fingerprints no state, so it has cached no value a state holds as its
    /// normalized set (`DoInitFunctor.addElement`).
    pub(crate) is_before_initial_state: bool,
    pub(crate) trace_epoch: Option<u64>,
    trace_tuple: (Id, Id),
    /// Whether the machine computes the substitutes and the constant definitions as TLC does
    /// as it processes the spec (`SpecProcessor.processConstantDefns`), before it has made its
    /// checker or simulator (`TLCGlobals.mainChecker`), whose registers TLCExt reads.
    pub(crate) is_processing_constants: bool,
    pub(crate) dfid_waiting_for_worker: bool,
    pub(crate) is_probing_registers: bool,
    pub(crate) has_probed_unset_register: bool,
    /// Whether TLCSet("pause", TRUE) prompts, as TLC's breadth-first model checker does from its
    /// one worker and its main thread once it computes the initial states; elsewhere the engine
    /// declines it, but in a simulation, which has no model checker and ignores it.
    pub(crate) is_pause_prompted: bool,
    /// Whether the machine runs TLC's startup, the constant definitions and then the
    /// assumptions, on the one thread TLC runs them on, before any state: a recursive function
    /// TLC keeps lazy may print as it is applied or converted only there
    /// (`Compiler::kept_lazy_conversion`).
    pub(crate) is_starting: bool,
    /// Where the simulation generates (`-generate`), the walk of an action: the worker's
    /// generator, and whether the walk kept a successor, past which TLC's walk stops.
    pub(crate) generate: Option<Generate>,
    pub(crate) split: Option<Box<crate::split::Split>>,
    passed: Vec<Id>,
    // Where each field read last found its key, which each machine keeps for its own thread.
    field_hints: Box<[Cell<u32>]>,
    set_index: Vec<SetIndexEntry>,
    set_index_tags: Vec<u8>,
}

const SET_INDEX_SLOTS: usize = 32;
const SET_INDEX_MIN_SIZE: usize = 8;
const SET_INDEX_PROMOTE_HITS: u8 = 3;
const SET_INDEX_MAX_BUCKETS: usize = 32;
const UNINDEXED_KIND: u8 = u8::MAX;
const PENDING_KIND: u8 = u8::MAX - 1;
const NO_SET: Id = u32::MAX;

struct SetIndexEntry {
    set: Id,
    key: Id,
    generation: u32,
    value_kind: u8,
    hits: u8,
    has_large_record: bool,
    model_type: u16,
    buckets: Vec<(Id, u32, u32, Id)>,
    elements: Vec<Id>,
}

impl Default for SetIndexEntry {
    fn default() -> Self {
        Self {
            set: NO_SET,
            key: NO_SET,
            generation: 0,
            value_kind: UNINDEXED_KIND,
            hits: 0,
            has_large_record: false,
            model_type: 0,
            buckets: Vec::new(),
            elements: Vec::new(),
        }
    }
}

pub(crate) struct Generate {
    pub(crate) random: JavaRandom,
    pub(crate) has_states: bool,
}

/// TLC's registers (`IdThread`'s local values and named registers): the value TLCSet stored under
/// each natural number, and under each name that starts with "s:", ids of the machine's store;
/// and the values TLC keeps of TLCEval in the semantic graph, which every worker reads alike.
#[derive(Clone, Debug, Default)]
pub struct Registers {
    pub numbered: Vec<Option<Id>>,
    pub named: Vec<(Id, Id)>,
    /// The value TLC keeps of each TLCEval it computed of an argument of constant level in an
    /// empty `Context`, by the argument's node (`TLCEval.tlcEvalConst`).
    pub kept: Vec<(NodeId, Id)>,
    /// How TLC built the value TLCSet last stored under each key, where the TLCSet knew: TLC
    /// keeps the value it was given, which prints as it was built.
    pub built: Vec<(Id, Arc<Construction>)>,
    /// Whether TLCSet("exit", TRUE) ran, which stops TLC's search once the worker finishes the
    /// state it is expanding (`ModelChecker.stop`).
    pub is_exit: bool,
    /// How many times TLCSet has set a register.
    pub writes: u64,
    /// How many times TLCSet has given a register another value, and as of which each last had
    /// one.
    pub changes: u64,
    pub numbered_changes: Vec<u64>,
    pub named_changes: Vec<(Id, u64)>,
    /// The system properties TLCSet("-D<name>", v) set, by name, each the string of the value's
    /// text (`System.setProperty`), which every worker reads alike.
    pub properties: Vec<(Vec<u16>, Id)>,
}

impl Registers {
    /// Notes that the register of a key, or with none any, has another value.
    pub(crate) fn note_change(&mut self, key: Option<RegisterKey>) {
        self.changes += 1;
        match key {
            Some(RegisterKey::Numbered(index)) => {
                if self.numbered_changes.len() <= index {
                    self.numbered_changes.resize(index + 1, 0);
                }
                self.numbered_changes[index] = self.changes;
            }
            Some(RegisterKey::Named(name)) => {
                self.named_changes.retain(|&(named, _)| named != name);
                self.named_changes.push((name, self.changes));
            }
            None => {}
        }
    }

    /// The last change of a register a definition reads.
    fn last_change(&self, reads: &RegisterReads) -> u64 {
        let Some(keys) = &reads.keys else {
            return self.changes;
        };
        keys.iter()
            .map(|key| match key {
                RegisterKey::Numbered(index) => {
                    self.numbered_changes.get(*index).copied().unwrap_or(0)
                }
                RegisterKey::Named(name) => self
                    .named_changes
                    .iter()
                    .find(|(named, _)| named == name)
                    .map_or(0, |&(_, change)| change),
            })
            .max()
            .unwrap_or(0)
    }

    pub fn is_empty(&self) -> bool {
        self.numbered.iter().all(Option::is_none)
            && self.named.is_empty()
            && self.properties.is_empty()
            && self.kept.is_empty()
    }

    /// The value TLC keeps of the TLCEval of an argument, once it computed it.
    pub fn get_kept(&self, argument: NodeId) -> Option<Id> {
        self.kept
            .iter()
            .find(|&&(kept, _)| kept == argument)
            .map(|&(_, value)| value)
    }

    /// How TLC built the value under a key, where TLCSet knew.
    pub fn get_built(&self, key: Id) -> Option<&Arc<Construction>> {
        self.built
            .iter()
            .find(|&&(built, _)| built == key)
            .map(|(_, construction)| construction)
    }

    pub fn set_built(&mut self, key: Id, construction: &Arc<Construction>) {
        match self.built.iter_mut().find(|(built, _)| *built == key) {
            Some(entry) => entry.1 = Arc::clone(construction),
            None => self.built.push((key, Arc::clone(construction))),
        }
    }

    /// Unsets the named registers, as a new run of DFID's worker starts.
    pub fn clear_named(&mut self) {
        let named = std::mem::take(&mut self.named);
        self.changes += 1;
        self.named_changes = named
            .iter()
            .map(|&(name, _)| (name, self.changes))
            .collect();
        self.built
            .retain(|(key, _)| !named.iter().any(|&(name, _)| name == *key));
    }
}

impl<'p> Machine<'p> {
    /// Where a field read last found its key, an index into the record's keys.
    #[inline(always)]
    pub(crate) fn field_hint(&self, hint: u32) -> u32 {
        self.field_hints.get(hint as usize).map_or(0, Cell::get)
    }

    #[inline(always)]
    pub(crate) fn set_field_hint(&self, hint: u32, position: u32) {
        if let Some(cell) = self.field_hints.get(hint as usize) {
            cell.set(position);
        }
    }

    pub fn new(program: &'p Program, store: Store) -> Machine<'p> {
        Machine {
            debug_constants: program.debug_constants.clone(),
            debug_disabled: false,
            debug_node: None,
            debug_exception: false,
            store,
            cur: vec![UNASSIGNED; program.width],
            next: vec![UNASSIGNED; program.width],
            locals: vec![0; program.slot_count],
            stack: Vec::with_capacity(1024),
            epoch: 0,
            epoch_count: 0,
            program,
            tables: program
                .memo_tables
                .iter()
                .map(|&(width, is_kept)| {
                    if is_kept {
                        MemoTable::kept(width)
                    } else {
                        MemoTable::new(width)
                    }
                })
                .collect(),
            deep_tables: Vec::new(),
            read_tables: (0..program.read_table_count)
                .map(|_| ReadTable::default())
                .collect(),
            evaluation: (Evaluation::default(), Evaluation::NONE),
            evaluations: 0,
            epochs: (0..program.epoch_count)
                .map(|_| EpochCache::default())
                .collect(),
            order_tables: Vec::new(),
            bindings: vec![BoundValue::default(); program.bindings.len()],
            kept_count: 0,
            onces: vec![EMPTY; program.once_count],
            deep_onces: vec![(EMPTY, 0); program.once_count],
            rounds: vec![u64::MAX; program.round_count],
            settled_rounds: vec![false; program.round_count],
            unsettled_passes: 0,
            parts_round: 0,
            parts_rounds: 0,
            depth: 0,
            recursion_limit: MAXIMUM_RECURSION,
            reach: 0,
            assigned: 0,
            is_past_walk: false,
            assigned_shapes: None,
            is_membership_unsafe: false,
            piece_bits: 0,
            spare_states: Vec::new(),
            output: Vec::new(),
            existing_serialize_file: None,
            deferred: None,
            random: JavaRandom::seeded(program.random_seed),
            startup_random: 0,
            startup_values: None,
            keeping_lazy_function_value: false,
            last_kept_lazy_record: crate::memo::EMPTY,
            kept_lazy_records: std::collections::HashSet::default(),
            applying_construction: None,
            kept_lazy_function: EMPTY,
            retried_reads: 0,
            guarding_function_body_warnings: false,
            guarding_atom_warnings: false,
            collecting_atom_warnings: false,
            watching_atom_warnings: false,
            has_atom_warned: false,
            registers: Registers::default(),
            simulation: SimulationRun::default(),
            is_successor_seen: None,
            is_print_raced: false,
            declined_worker_print: false,
            is_worker_evaluating: false,
            worker_prints: WorkerPrints::default(),
            tlc_caches: HashMap::new(),
            fingerprints: Fingerprints::new(program.polynomial()),
            lazy_functions: Vec::new(),
            held: vec![None; program.width],
            is_before_initial_state: false,
            trace_epoch: None,
            trace_tuple: (UNASSIGNED, UNASSIGNED),
            generate: None,
            split: None,
            is_processing_constants: false,
            dfid_waiting_for_worker: false,
            is_probing_registers: false,
            has_probed_unset_register: false,
            is_pause_prompted: false,
            is_starting: false,
            passed: vec![EMPTY; program.pass_count],
            field_hints: (0..program.hint_count).map(|_| Cell::new(0)).collect(),
            set_index: Vec::new(),
            set_index_tags: Vec::new(),
        }
    }

    fn ensure_set_index(&mut self, set: Id, key: Id, target: Id, hint: u32) -> Option<usize> {
        let size = self.store.size_of(set) as usize;
        if size < SET_INDEX_MIN_SIZE {
            return None;
        }
        let target_kind = self.store.kind_of(target);
        if target_kind > KIND_MODEL {
            return None;
        }
        if self.set_index.is_empty() {
            self.set_index
                .resize_with(SET_INDEX_SLOTS, Default::default);
        }
        let slot = ((set.wrapping_mul(0x9e37_79b1) ^ key.wrapping_mul(0x85eb_ca6b)) as usize)
            & (SET_INDEX_SLOTS - 1);
        let generation = self.store.generation();
        let entry = &mut self.set_index[slot];
        if entry.set != set || entry.key != key || entry.generation != generation {
            entry.set = set;
            entry.key = key;
            entry.generation = generation;
            entry.value_kind = PENDING_KIND;
            entry.hits = 1;
            entry.has_large_record = false;
            entry.model_type = 0;
            entry.buckets.clear();
            entry.elements.clear();
            return None;
        }
        if entry.value_kind == PENDING_KIND {
            entry.hits = entry.hits.saturating_add(1);
            if entry.hits < SET_INDEX_PROMOTE_HITS {
                return None;
            }
            entry.value_kind = UNINDEXED_KIND;

            let elements = self.store.set_elements(set);
            self.set_index_tags.clear();
            self.set_index_tags.reserve(elements.len());
            let mut position = self.field_hints.get(hint as usize).map_or(0, Cell::get);
            let mut uniform_kind = UNINDEXED_KIND;
            let mut uniform_model_type: u16 = 0;
            let mut has_large_record = false;
            let mut valid = true;
            for &element in elements {
                let is_large = self.store.size_of(element) > 16;
                if !self.store.is_record(element)
                    || (is_large && self.store.has_unordered_strings())
                {
                    valid = false;
                    break;
                }
                has_large_record |= is_large;
                let Some(val) = self.store.field_by_id(element, key, &mut position) else {
                    valid = false;
                    break;
                };
                let kind = self.store.kind_of(val);
                if kind > KIND_MODEL {
                    valid = false;
                    break;
                }
                if uniform_kind == UNINDEXED_KIND {
                    uniform_kind = kind;
                    if kind == KIND_MODEL {
                        uniform_model_type = self.store.get_model_type(val);
                    }
                } else if kind != uniform_kind {
                    valid = false;
                    break;
                } else if kind == KIND_MODEL {
                    let mt = self.store.get_model_type(val);
                    if mt != 0 {
                        if uniform_model_type == 0 {
                            uniform_model_type = mt;
                        } else if uniform_model_type != mt {
                            valid = false;
                            break;
                        }
                    }
                }
                let tag = if let Some((index, bucket)) = entry
                    .buckets
                    .iter_mut()
                    .enumerate()
                    .find(|(_, bucket)| bucket.0 == val)
                {
                    bucket.1 += 1;
                    index as u8
                } else {
                    if entry.buckets.len() >= SET_INDEX_MAX_BUCKETS {
                        valid = false;
                        break;
                    }
                    let index = entry.buckets.len() as u8;
                    entry.buckets.push((val, 1, 0, NO_SET));
                    index
                };
                self.set_index_tags.push(tag);
            }
            if !valid {
                entry.buckets.clear();
                return None;
            }
            let mut total = 0u32;
            for bucket in &mut entry.buckets {
                let count = bucket.1;
                bucket.1 = total;
                bucket.2 = 0;
                total += count;
            }
            entry.elements.resize(total as usize, 0);
            for (&element, &tag) in elements.iter().zip(self.set_index_tags.iter()) {
                let bucket = &mut entry.buckets[tag as usize];
                entry.elements[(bucket.1 + bucket.2) as usize] = element;
                bucket.2 += 1;
            }
            entry.value_kind = uniform_kind;
            entry.model_type = uniform_model_type;
            entry.has_large_record = has_large_record;
        }
        let entry = &self.set_index[slot];
        if entry.value_kind == UNINDEXED_KIND
            || entry.value_kind != target_kind
            || (entry.has_large_record && self.store.has_unordered_strings())
        {
            return None;
        }
        if target_kind == KIND_MODEL {
            let target_mt = self.store.get_model_type(target);
            if target_mt != 0 && entry.model_type != 0 && target_mt != entry.model_type {
                return None;
            }
        }
        Some(slot)
    }

    pub(crate) fn push_discriminant_bucket(
        &mut self,
        set: Id,
        key: Id,
        target: Id,
        hint: u32,
    ) -> Option<usize> {
        let slot = self.ensure_set_index(set, key, target, hint)?;
        let at = self.stack.len();
        let entry = &self.set_index[slot];
        if let Some(&(_, start, len, _)) = entry.buckets.iter().find(|bucket| bucket.0 == target) {
            let start = start as usize;
            self.stack
                .extend_from_slice(&entry.elements[start..start + len as usize]);
        }
        Some(at)
    }

    pub(crate) fn discriminant_bucket_len(
        &mut self,
        set: Id,
        key: Id,
        target: Id,
        hint: u32,
    ) -> Option<usize> {
        let slot = self.ensure_set_index(set, key, target, hint)?;
        let entry = &self.set_index[slot];
        let len = entry
            .buckets
            .iter()
            .find(|bucket| bucket.0 == target)
            .map_or(0, |bucket| bucket.2 as usize);
        Some(len)
    }

    pub(crate) fn discriminant_filtered_set(
        &mut self,
        set: Id,
        key: Id,
        target: Id,
        hint: u32,
    ) -> Option<Id> {
        let slot = self.ensure_set_index(set, key, target, hint)?;
        let entry = &mut self.set_index[slot];
        let Some(bucket) = entry.buckets.iter_mut().find(|bucket| bucket.0 == target) else {
            return Some(EMPTY_SET);
        };
        if bucket.3 != NO_SET {
            return Some(bucket.3);
        }
        let filtered = if bucket.2 == self.store.size_of(set) {
            set
        } else {
            let start = bucket.1 as usize;
            let end = start + bucket.2 as usize;
            self.store.set_of_sorted(&entry.elements[start..end])
        };
        bucket.3 = filtered;
        Some(filtered)
    }

    #[inline(always)]
    pub(crate) fn note_assigned(&mut self, variable: usize, value: Id, is_initial: bool) {
        if let Some(join) = self
            .assigned_shapes
            .as_mut()
            .and_then(|joins| joins.get_mut(variable))
            && (is_initial || self.cur[variable] != value)
        {
            self.store.join_shape(join, value);
        }
    }

    pub(crate) fn note_unsafe_membership(&mut self) {
        self.is_membership_unsafe |= self.assigned_shapes.is_some();
    }

    /// Seeds the draws of a state's expansion with its fingerprint, as TLC's workers do.
    pub(crate) fn seed_random(&mut self, fingerprint: u64) {
        self.random = JavaRandom::seeded(fingerprint ^ self.program.random_seed);
    }

    /// Lets each memo table take no more than `entries` entries, such as its share of the room of
    /// the machines of a search on threads, so that the tables of all of them take about what one
    /// machine's do.
    pub fn limit_memo(&mut self, entries: usize) {
        for table in &mut self.tables {
            table.limit(entries);
        }
        for table in &mut self.read_tables {
            table.limit(entries);
        }
    }

    pub(crate) fn fork(&self, store: Store) -> Option<Machine<'p>> {
        if !self.lazy_functions.is_empty() {
            return None;
        }
        let mut fork = Machine::new(self.program, store);
        fork.locals.clone_from(&self.locals);
        fork.onces.clone_from(&self.onces);
        fork.deep_onces.clone_from(&self.deep_onces);
        fork.random = self.random;
        fork.startup_random = self.startup_random;
        fork.startup_values.clone_from(&self.startup_values);
        fork.debug_constants.clone_from(&self.debug_constants);
        fork.registers.clone_from(&self.registers);
        fork.read_tables.iter_mut().for_each(ReadTable::forget_all);
        fork.simulation.clone_from(&self.simulation);
        fork.tlc_caches.clone_from(&self.tlc_caches);
        fork.trace_epoch = self.trace_epoch;
        fork.trace_tuple = self.trace_tuple;
        Some(fork)
    }

    pub(crate) fn adopt_onces(&mut self, onces: &[Id], deep_onces: &[(Id, u32)]) {
        for (own, &other) in self.onces.iter_mut().zip(onces) {
            if *own == EMPTY {
                *own = other;
            }
        }
        for (own, &other) in self.deep_onces.iter_mut().zip(deep_onces) {
            if own.0 == EMPTY {
                *own = other;
            }
        }
    }

    /// Forgets what the caches hold of ids from `bound` on, which the store has let go of.
    pub fn forget_from(&mut self, bound: Id) {
        self.fingerprints.forget_from(bound);
        if !self.tlc_caches.is_empty() {
            self.tlc_caches.retain(|_, value| *value < bound);
        }
        for table in &mut self.tables {
            table.forget_from(bound);
        }
        for table in &mut self.read_tables {
            table.forget_from(bound);
        }
        for cache in &mut self.epochs {
            *cache = EpochCache::default();
        }
        self.bindings.fill(BoundValue::default());
        for once in self
            .onces
            .iter_mut()
            .filter(|once| **once >= bound && **once != RETRIED_ONCE)
        {
            *once = EMPTY;
        }
        for once in self.deep_onces.iter_mut().filter(|once| once.0 >= bound) {
            *once = (EMPTY, 0);
        }
        for passed in self.passed.iter_mut().filter(|passed| **passed >= bound) {
            *passed = EMPTY;
        }
        self.spare_states.clear();
        for entry in &mut self.set_index {
            if entry.set == NO_SET {
                continue;
            }
            if entry.set >= bound || entry.key >= bound {
                entry.set = NO_SET;
            } else {
                for bucket in &mut entry.buckets {
                    if bucket.3 >= bound {
                        bucket.3 = NO_SET;
                    }
                }
            }
        }
    }

    /// Lets go of the values the store interned since `extent`, once nothing being evaluated holds
    /// one, and forgets what the caches hold of them. Where the machine keeps one for good, such as
    /// in a register or as a constant computed once, it keeps them all.
    pub(crate) fn release_values(&mut self, extent: &Extent, lazy_function_count: usize) -> bool {
        let bound = extent.values() as Id;
        let is_new = |id: Id| id >= bound && id != EMPTY && id != RETRIED_ONCE;
        let registers = &self.registers;
        let is_held = self.onces.iter().any(|&once| is_new(once))
            || self.deep_onces.iter().any(|once| is_new(once.0))
            || registers.numbered.iter().flatten().any(|&id| is_new(id))
            || registers
                .named
                .iter()
                .any(|&(name, id)| is_new(name) || is_new(id))
            || registers.kept.iter().any(|&(_, id)| is_new(id))
            || registers.properties.iter().any(|&(_, id)| is_new(id))
            || !registers.built.is_empty()
            || self.tlc_caches.values().any(|&id| is_new(id))
            || self.lazy_functions.len() != lazy_function_count
            || self.kept_lazy_records.iter().any(|&id| is_new(id))
            || self.store.has_new_record_keys(extent);
        if is_held {
            return false;
        }
        self.store.truncate(extent);
        self.forget_from(bound);
        self.held.fill(None);
        if is_new(self.last_kept_lazy_record) {
            self.last_kept_lazy_record = EMPTY;
        }
        if is_new(self.kept_lazy_function) {
            self.kept_lazy_function = EMPTY;
        }
        self.trace_tuple = (UNASSIGNED, UNASSIGNED);
        true
    }

    /// Clears caches populated during a diverted initial-state probe before replaying it.
    pub(crate) fn clear_caches(&mut self) {
        for table in &mut self.tables {
            table.forget_from(0);
        }
        self.read_tables.iter_mut().for_each(ReadTable::forget_all);
        for cache in &mut self.epochs {
            *cache = EpochCache::default();
        }
        self.bindings.fill(BoundValue::default());
        self.passed.fill(EMPTY);
        for entry in &mut self.set_index {
            entry.set = NO_SET;
        }
    }

    /// A number no current state has had, for the caches of expressions that read many
    /// variables: a state keeps its epoch while it is current and unchanged, and 0 marks one
    /// nothing may cache by.
    pub fn next_epoch(&mut self) -> u64 {
        self.epoch_count += 1;
        self.epoch_count
    }

    /// Makes a state current, under an epoch from [`Machine::next_epoch`], or 0.
    pub fn set_current(&mut self, state: &[Id], epoch: u64) {
        self.cur.clear();
        self.cur.extend_from_slice(state);
        self.epoch = epoch;
    }

    /// Makes a state the next one, which primed variables read; [`UNASSIGNED`] marks a variable
    /// without a value.
    pub fn set_next(&mut self, state: &[Id]) {
        self.next.clear();
        self.next.extend_from_slice(state);
    }

    /// TLCExt's Trace, the records of the states from an initial state to the current one
    /// (`TLCExt.getTrace`): the behavior at `TRACE_SLOT` where the current state is the one the
    /// search expands, and otherwise, as the search checks a successor or an initial state, that
    /// behavior and the current state's record, which TLC gives only of a state whose variables
    /// are all assigned.
    pub(crate) fn trace(&mut self) -> Outcome<Id> {
        let Some(epoch) = self.trace_epoch else {
            return Err(Bail(TRACE_UNKEPT));
        };
        let behavior = self.behavior_tuple();
        let is_expanded = self.epoch == epoch;
        if !is_expanded && self.cur.contains(&UNASSIGNED) {
            return Err(Bail(TRACE_OF_INCOMPLETE_STATE));
        }
        // TLC rebuilds the states before the one it gives the trace of, from the initial
        // predicate on, as it found them: past the state expanded, a successor's trace is
        // rebuilt through the state expanded, which a state constraint's needn't be, as TLC
        // writes a successor to its trace only once the constraints hold.
        let length = self.store.tuple_elements(behavior).len();
        let rebuilt = if is_expanded {
            length.saturating_sub(1)
        } else {
            length
        };
        let trace = self
            .program
            .trace_record
            .as_ref()
            .expect("a spec that reads Trace");
        if rebuilt >= 1 && trace.is_init_effectful || rebuilt >= 2 && trace.is_next_effectful {
            return Err(Bail(TRACE_REBUILT_WITH_EFFECTS));
        }
        if is_expanded {
            return Ok(behavior);
        }
        let record = self.state_record(&self.cur.clone());
        Ok(self.store.append_tuple(behavior, record))
    }

    fn behavior_tuple(&mut self) -> Id {
        let list = self.locals[crate::compile::TRACE_SLOT as usize];
        if self.trace_tuple.0 == list {
            return self.trace_tuple.1;
        }
        let mut records = Vec::new();
        let mut rest = list;
        while rest != tla_values::store::EMPTY_TUPLE {
            let &[prefix, record] = self.store.tuple_elements(rest) else {
                unreachable!("a behavior is a list of pairs");
            };
            records.push(record);
            rest = prefix;
        }
        records.reverse();
        let tuple = self.store.tuple_of(&records);
        self.trace_tuple = (list, tuple);
        tuple
    }

    /// A state as the record TLC makes of it for TLCExt's Trace (`RecordValue(TLCState)`).
    pub(crate) fn state_record(&mut self, state: &[Id]) -> Id {
        let trace = self
            .program
            .trace_record
            .as_ref()
            .expect("a spec that reads Trace");
        let values: Vec<Id> = trace
            .order
            .iter()
            .map(|&variable| state[variable])
            .collect();
        self.store.record_of(&trace.shape, &values)
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn current(&self) -> &[Id] {
        &self.cur
    }

    /// The next state, [`UNASSIGNED`] where a variable has no value.
    pub fn next(&self) -> &[Id] {
        &self.next
    }

    /// Forgets the walk's assignments, as `resetAssigned` does before a state is expanded.
    pub fn reset_assigned(&mut self) {
        self.assigned = 0;
    }

    pub fn set_slot(&mut self, slot: u32, value: Id) {
        self.locals[slot as usize] = value;
    }

    pub fn evaluate(&mut self, eval: &Eval) -> Outcome<Id> {
        eval(self)
    }

    pub fn memo_statistics(&self) -> Vec<MemoStatistics> {
        self.tables
            .iter()
            .map(|table| MemoStatistics {
                width: table.width(),
                size: table.size(),
                lookups: table.lookups(),
                hits: table.hits(),
                is_enabled: table.is_enabled(),
            })
            .collect()
    }

    #[inline(always)]
    pub(crate) fn read_current(&self, variable: u32) -> Outcome<Id> {
        match self.cur[variable as usize] {
            UNASSIGNED => Err(Bail("variable not assigned")),
            value => Ok(value),
        }
    }

    #[inline(always)]
    pub(crate) fn read_next(&self, variable: u32) -> Outcome<Id> {
        match self.next[variable as usize] {
            UNASSIGNED => Err(Bail("primed variable not assigned")),
            value => Ok(value),
        }
    }

    #[inline(always)]
    pub(crate) fn read_key(&self, key: Key) -> Id {
        match key {
            Key::Current(variable) => self.cur[variable as usize],
            Key::Next(variable) => self.next[variable as usize],
            Key::Slot(slot) => self.locals[slot as usize],
        }
    }

    #[inline(always)]
    pub(crate) fn lookup<const WIDTH: usize>(
        &mut self,
        table: usize,
        keys: &[Key; WIDTH],
        inner: &Eval,
    ) -> Outcome<Id> {
        if !self.tables[table].is_enabled() {
            return inner(self);
        }
        let read = keys.map(|key| self.read_key(key));
        let (known, height) = self.tables[table].find(&read);
        if known != EMPTY && height == 0 {
            return Ok(known);
        }
        self.lookup_further(table, &read, known, height, inner)
    }

    #[inline(never)]
    fn lookup_further(
        &mut self,
        table: usize,
        read: &[Id],
        known: Id,
        height: u32,
        inner: &Eval,
    ) -> Outcome<Id> {
        if known != EMPTY {
            self.reach_cached(height)?;
            return Ok(known);
        }
        let output_at = self.output.len();
        let outer = self.reach_from_here();
        let value = inner(self);
        let height = self.reached_below(outer);
        let value = value?;
        if self.output.len() == output_at && value != self.kept_lazy_function {
            self.tables[table].set_with_height(read, value, height);
        }
        Ok(value)
    }

    /// Reads a name bound once: TLC binds a LET definition or an operator's argument to a
    /// `LazyValue`, which computes it where the body first reads it and keeps the value for its
    /// other reads of the same states. The value is kept by what the expression read, so a read
    /// finds it wherever those are the same, and it is computed, with its failure, only where
    /// one reads it. Nothing is kept of an evaluation that printed a warning or kept a function
    /// lazy, as a memo table keeps nothing of one (`lookup_further`).
    #[inline(always)]
    pub(crate) fn binding<const WIDTH: usize>(
        &mut self,
        index: usize,
        keys: &[Key; WIDTH],
        inner: &Eval,
    ) -> Outcome<Id> {
        let read = keys.map(|key| self.read_key(key));
        let known = &self.bindings[index];
        let mut is_known = known.value < UNKEYED && known.height == 0;
        for (place, &key) in read.iter().enumerate() {
            is_known &= known.read[place] == key;
        }
        if is_known {
            return Ok(known.value);
        }
        self.bind(index, &read, inner)
    }

    #[inline(never)]
    fn bind(&mut self, index: usize, read: &[Id], inner: &Eval) -> Outcome<Id> {
        let known = &self.bindings[index];
        if known.value < UNKEYED && known.read.iter().zip(read).all(|(kept, key)| kept == key) {
            let (value, height) = (known.value, known.height);
            self.reach_cached(height)?;
            return Ok(value);
        }
        let output_at = self.output.len();
        let outer = self.reach_from_here();
        let value = inner(self);
        let height = self.reached_below(outer);
        let value = value?;
        if self.output.len() == output_at && value != self.kept_lazy_function {
            self.keep_binding(index, read, value, height);
        }
        Ok(value)
    }

    fn keep_binding(&mut self, index: usize, read: &[Id], value: Id, height: u32) {
        self.kept_count += 1;
        let kept = &mut self.bindings[index];
        kept.kept_at = self.kept_count;
        kept.read[..read.len()].copy_from_slice(read);
        kept.value = value;
        kept.height = height;
    }

    // The value of a name bound once, to key an expression by, UNKEYED where it can't key one, or
    // EMPTY where it isn't known. One the expression may leave unread isn't computed here unless
    // it is cheap: it may cost more than the expression, or never end.
    #[inline(always)]
    fn binding_key(&mut self, index: u32, is_computed: bool) -> (Id, u32) {
        let program = self.program;
        let bound = &program.bindings[index as usize];
        let known = &self.bindings[index as usize];
        let mut is_known = known.value != EMPTY;
        for (place, &key) in bound.keys.iter().enumerate() {
            is_known &= known.read[place] == self.read_key(key);
        }
        if is_known {
            let (value, height) = (known.value, known.height);
            return if value != UNKEYED && self.store.is_own(value) {
                (UNKEYED, 0)
            } else {
                (value, height)
            };
        }
        if is_computed {
            self.bind_key(index)
        } else {
            (EMPTY, 0)
        }
    }

    #[inline(never)]
    fn bind_key(&mut self, index: u32) -> (Id, u32) {
        let program = self.program;
        let bound = &program.bindings[index as usize];
        let width = bound.keys.len();
        let mut read = [EMPTY; BINDING_KEYS];
        for (place, &key) in read.iter_mut().zip(bound.keys.iter()) {
            *place = self.read_key(key);
        }
        let output_at = self.output.len();
        let stack_at = self.stack.len();
        let reach = std::mem::replace(&mut self.reach, self.depth);
        let keeping = std::mem::replace(&mut self.keeping_lazy_function_value, false);
        let applying = self.applying_construction.take();
        let kept = self.kept_lazy_function;
        let value = (bound.inner)(self);
        let height = self.reach.saturating_sub(self.depth);
        let is_kept_lazy =
            self.kept_lazy_function != kept || matches!(value, Ok(value) if value == kept);
        self.reach = reach;
        self.keeping_lazy_function_value = keeping;
        self.applying_construction = applying;
        self.kept_lazy_function = kept;
        self.stack.truncate(stack_at);
        match value {
            Ok(value) if self.output.len() == output_at && !is_kept_lazy => {
                self.keep_binding(index as usize, &read[..width], value, height);
                if self.store.is_own(value) {
                    (UNKEYED, 0)
                } else {
                    (value, height)
                }
            }
            _ => {
                self.output.truncate(output_at);
                self.keep_binding(index as usize, &read[..width], UNKEYED, 0);
                (UNKEYED, 0)
            }
        }
    }

    #[inline(always)]
    pub(crate) fn lookup_through<const WIDTH: usize>(
        &mut self,
        table: usize,
        keys: &[ThroughKey; WIDTH],
        inner: &Eval,
        plain: &Eval,
    ) -> Outcome<Id> {
        if !self.tables[table].is_enabled() {
            return plain(self);
        }
        let mut read = [EMPTY; WIDTH];
        let mut heights = [0; WIDTH];
        let mut is_deep = false;
        let mut unread = 0;
        for (place, &key) in keys.iter().enumerate() {
            read[place] = match key {
                ThroughKey::Read(key) => self.read_key(key),
                ThroughKey::Binding(index, is_computed) => {
                    match self.binding_key(index, is_computed) {
                        (UNKEYED, _) => {
                            self.note_unkeyed(table, index);
                            return plain(self);
                        }
                        (EMPTY, _) => {
                            unread |= 1 << place;
                            UNREAD
                        }
                        (value, height) => {
                            heights[place] = height;
                            is_deep |= height != 0;
                            value
                        }
                    }
                }
            };
        }
        if unread != 0 {
            match self.read_in_order(table, keys, &mut read, &mut heights, unread) {
                Some(0) => is_deep = heights.iter().any(|&height| height != 0),
                Some(unread) => return self.evaluate_unread(table, keys, &mut read, unread, plain),
                None => return plain(self),
            }
        }
        if is_deep {
            return self.lookup_deep(table, keys, &read, &heights, inner, plain);
        }
        let (known, height) = self.tables[table].find(&read);
        if known != EMPTY && height == 0 {
            if self.program.is_epoch_checked && inner(self)? != known {
                panic!("a memo table keyed by names bound once hit a stale value");
            }
            return Ok(known);
        }
        self.lookup_further(table, &read, known, height, inner)
    }

    // One only this thread's store holds so far may key the table later.
    fn note_unkeyed(&mut self, table: usize, index: u32) {
        if self.bindings[index as usize].value == UNKEYED {
            self.count_unkeyed(table);
        }
    }

    fn count_unkeyed(&mut self, table: usize) {
        let beside = match self.deep_tables.get(table) {
            Some(&deep) if deep != 0 && self.tables[deep].is_enabled() => {
                self.tables[deep].lookups()
            }
            _ => 0,
        };
        self.tables[table].note_unkeyed(beside);
    }

    #[inline(always)]
    fn deep_table(&mut self, table: usize, width: usize) -> usize {
        match self.deep_tables.get(table) {
            Some(&deep) if deep != 0 => deep,
            _ => self.make_deep_table(table, width),
        }
    }

    #[cold]
    fn make_deep_table(&mut self, table: usize, width: usize) -> usize {
        let deep = self.tables.len();
        let mut made = MemoTable::deep(width + 1);
        made.limit(self.tables[table].maximum());
        self.tables.push(made);
        self.deep_tables.resize(deep, 0);
        self.deep_tables[table] = deep;
        deep
    }

    /// Looks up an expression keyed by names some of whose evaluations made recursive calls. How
    /// deep its own evaluation goes then follows from how deep theirs went too, so a table beside
    /// its own, made where one is first read, keys it by those heights as well.
    #[inline(never)]
    fn lookup_deep(
        &mut self,
        table: usize,
        keys: &[ThroughKey],
        read: &[Id],
        heights: &[u32],
        inner: &Eval,
        plain: &Eval,
    ) -> Outcome<Id> {
        let width = keys.len();
        if width == MAXIMUM_MEMO_WIDTH {
            self.count_unkeyed(table);
            return plain(self);
        }
        let deep = self.deep_table(table, width);
        if !self.tables[deep].is_enabled() {
            self.count_unkeyed(table);
            return plain(self);
        }
        let bound = keys
            .iter()
            .zip(heights)
            .filter(|(key, _)| matches!(key, ThroughKey::Binding(..)))
            .map(|(_, &height)| height);
        let Some(packed) = pack_heights(bound) else {
            self.count_unkeyed(table);
            return plain(self);
        };
        let mut whole = [EMPTY; MAXIMUM_MEMO_WIDTH];
        whole[..width].copy_from_slice(read);
        whole[width] = self.store.int(packed)?;
        let whole = &whole[..=width];
        let (known, height) = self.tables[deep].find(whole);
        if known != EMPTY && self.program.is_epoch_checked && inner(self)? != known {
            panic!("a memo table keyed by names bound once hit a stale value");
        }
        self.lookup_further(deep, whole, known, height, inner)
    }

    #[inline(always)]
    fn order_table(&mut self, table: usize, width: usize) -> usize {
        match self.order_tables.get(table) {
            Some(&order) if order != 0 => order,
            _ => self.make_order_table(table, width),
        }
    }

    #[cold]
    fn make_order_table(&mut self, table: usize, width: usize) -> usize {
        let order = self.tables.len();
        let mut made = MemoTable::new(width + 1);
        made.limit(self.tables[table].maximum());
        self.tables.push(made);
        self.order_tables.resize(order, 0);
        self.order_tables[table] = order;
        order
    }

    /// Computes the names an expression may leave unread that it did read, given the values of the
    /// names computed before them, where it was last evaluated: it would compute them here too.
    /// Returns which are left, as bits by their places in the key, or nothing where one can't key
    /// the expression.
    #[inline(never)]
    fn read_in_order(
        &mut self,
        table: usize,
        keys: &[ThroughKey],
        read: &mut [Id],
        heights: &mut [u32],
        mut unread: u32,
    ) -> Option<u32> {
        let order = self.order_table(table, keys.len());
        while unread != 0 {
            if !self.tables[order].is_enabled() {
                return None;
            }
            let key = order_key(read, unread);
            let (next, _) = self.tables[order].find(&key[..=read.len()]);
            if next == EMPTY {
                break;
            }
            let place = next as usize;
            let ThroughKey::Binding(index, _) = keys[place] else {
                unreachable!("only a name bound once is left unread");
            };
            (read[place], heights[place]) = match self.binding_key(index, true) {
                (UNKEYED, _) => {
                    self.note_unkeyed(table, index);
                    return None;
                }
                known => known,
            };
            unread &= !(1 << place);
        }
        Some(unread)
    }

    /// Evaluates an expression and keeps which of its unread names it computed, in order. It may
    /// have read one it didn't compute, out of a table keyed by what the name reads, so it is
    /// never kept as one that leaves a name unread.
    #[inline(never)]
    fn evaluate_unread(
        &mut self,
        table: usize,
        keys: &[ThroughKey],
        read: &mut [Id],
        mut unread: u32,
        plain: &Eval,
    ) -> Outcome<Id> {
        let kept_before = self.kept_count;
        let result = plain(self)?;
        if self.kept_count == kept_before {
            return Ok(result);
        }
        let order = self.order_table(table, keys.len());
        let mut after = kept_before;
        while let Some((kept_at, place, value)) = keys
            .iter()
            .enumerate()
            .filter_map(|(place, &key)| match key {
                ThroughKey::Binding(index, _) if unread & 1 << place != 0 => {
                    let (value, _) = self.binding_key(index, false);
                    let kept_at = self.bindings[index as usize].kept_at;
                    (value != EMPTY && kept_at > after).then_some((kept_at, place, value))
                }
                _ => None,
            })
            .min()
        {
            let key = order_key(read, unread);
            let key = &key[..=read.len()];
            if self.tables[order].find(key).0 == EMPTY {
                self.tables[order].set(key, place as u32);
            }
            if value == UNKEYED {
                break;
            }
            read[place] = value;
            unread &= !(1 << place);
            after = kept_at;
        }
        Ok(result)
    }

    pub(crate) fn epoch_lookup(
        &mut self,
        cache: usize,
        slots: &[u32],
        inner: &Eval,
    ) -> Outcome<Id> {
        if self.epoch == 0 || !self.epochs[cache].is_enabled() {
            return inner(self);
        }
        let epoch = self.epoch;
        let mut keys = [0; EPOCH_KEYS];
        for (index, &slot) in slots.iter().enumerate() {
            keys[index] = self.locals[slot as usize];
        }
        let entry = EpochCache::entry(&keys);
        let known = self.epochs[cache].get(epoch, entry, &keys);
        if known != EMPTY {
            if self.program.is_epoch_checked && inner(self)? != known {
                panic!("an epoch cache hit a stale value");
            }
            self.reach_cached(self.epochs[cache].height(entry))?;
            return Ok(known);
        }
        let output_at = self.output.len();
        let outer = self.reach_from_here();
        let value = inner(self);
        let height = self.reached_below(outer);
        let value = value?;
        if self.output.len() == output_at && value != self.kept_lazy_function {
            self.epochs[cache].set(epoch, entry, &keys, value, height);
        }
        Ok(value)
    }

    /// Evaluates an expression that reads nothing once. One whose evaluation nests recursive
    /// calls is kept with how deep they went, which reading it counts (`reach_cached`), as TLC
    /// evaluates it again where it reads it.
    pub(crate) fn once(&mut self, once: usize, inner: &Eval) -> Outcome<Id> {
        if let Some(known) = self.known_once(once)? {
            return Ok(known);
        }
        let outer = self.reach_from_here();
        let value = inner(self);
        let height = self.reached_below(outer);
        let value = value?;
        if value != self.kept_lazy_function {
            self.keep_once(once, value, height);
        }
        Ok(value)
    }

    #[inline(always)]
    fn known_once(&mut self, once: usize) -> Outcome<Option<Id>> {
        let known = self.onces[once];
        if known != EMPTY {
            return Ok(Some(known));
        }
        let (deep, height) = self.deep_onces[once];
        if deep != EMPTY {
            self.reach_cached(height)?;
            return Ok(Some(deep));
        }
        Ok(None)
    }

    fn keep_once(&mut self, once: usize, value: Id, height: u32) {
        if height == 0 {
            self.onces[once] = value;
        } else {
            self.deep_onces[once] = (value, height);
        }
    }

    /// Evaluates a definition TLC computes once at startup (`processConstantDefns`), whose value
    /// it then reads wherever it is used, however deep its evaluation went.
    pub(crate) fn constant_once(&mut self, once: usize, inner: &Eval) -> Outcome<Id> {
        let known = self.onces[once];
        // One that failed as TLC started TLC keeps no value of (`processConstantDefns` swallows
        // the failure before `setToolObject`), and evaluates again at every use, with its prints
        // and draws, though it computed at a use before.
        if known == RETRIED_ONCE {
            self.retried_reads = self.retried_reads.wrapping_add(1);
            return inner(self);
        }
        if known != EMPTY {
            return Ok(known);
        }
        let value = inner(self)?;
        if value != self.kept_lazy_function {
            self.onces[once] = value;
        }
        Ok(value)
    }

    #[inline(always)]
    fn reach_from_here(&mut self) -> u32 {
        std::mem::replace(&mut self.reach, self.depth)
    }

    #[inline(always)]
    fn reached_below(&mut self, outer: u32) -> u32 {
        let height = self.reach.saturating_sub(self.depth);
        self.reach = self.reach.max(outer);
        height
    }

    /// Reads a cached value whose evaluation nested `height` recursive calls below where it ran:
    /// TLC keeps no cache and evaluates it again here, so its stack goes that much deeper than
    /// this call's, and past the bound the engine stops as it does for a call it makes
    /// (`MAXIMUM_RECURSION`).
    #[inline(always)]
    fn reach_cached(&mut self, height: u32) -> Outcome<()> {
        if height == 0 {
            return Ok(());
        }
        let reached = self.depth.saturating_add(height);
        if reached > self.recursion_limit {
            return Err(Bail(TOO_DEEP));
        }
        self.reach = self.reach.max(reached);
        Ok(())
    }

    pub(crate) fn once_quiet(&mut self, once: usize, inner: &Eval) -> Outcome<Id> {
        if let Some(known) = self.known_once(once)? {
            return Ok(known);
        }
        let output_at = self.output.len();
        let outer = self.reach_from_here();
        let value = inner(self);
        let height = self.reached_below(outer);
        let value = value?;
        if self.output.len() == output_at && value != self.kept_lazy_function {
            self.keep_once(once, value, height);
        }
        Ok(value)
    }

    /// Evaluates the function of an application, with KeepLazy, and marks the constructors that
    /// may be its value. Where its arguments are values, the mark of an application whose
    /// function this one is holds again once its function is evaluated, as TLC applies it with
    /// that application's control (`FcnLambdaValue.apply`); otherwise it is dropped.
    pub(crate) fn function_value(
        &mut self,
        evaluate: &Eval,
        construction: Option<u32>,
        is_applied_to_values: bool,
    ) -> Outcome<Id> {
        let outer = self.keeping_lazy_function_value;
        let applying = self.applying_construction.take();
        let kept = self.kept_lazy_function;
        self.keeping_lazy_function_value = true;
        self.applying_construction = construction;
        let result = evaluate(self);
        self.keeping_lazy_function_value = outer;
        self.applying_construction = if is_applied_to_values { applying } else { None };
        self.kept_lazy_function = kept;
        result
    }

    pub(crate) fn take_applied_construction(&mut self, body: NodeId) -> bool {
        let program = self.program;
        let is_applied = self
            .applying_construction
            .is_some_and(|bodies| program.constructions[bodies as usize].contains(&body));
        if is_applied {
            self.applying_construction = None;
        }
        is_applied
    }

    pub(crate) fn constructed_function_body(&mut self, evaluate: &Eval) -> Outcome<Id> {
        let outer = self.guarding_function_body_warnings;
        self.guarding_function_body_warnings |= self.keeping_lazy_function_value;
        let result = evaluate(self);
        self.guarding_function_body_warnings = outer;
        result
    }

    pub(crate) fn effects(&self) -> (usize, u64, u64) {
        (
            self.output
                .iter()
                .filter(|output| !matches!(output, Printed::Warning(_)))
                .count(),
            self.random.state(),
            self.registers.writes,
        )
    }

    pub(crate) fn run_settled(
        &mut self,
        round: usize,
        run: impl FnOnce(&mut Self) -> Outcome<()>,
    ) -> Outcome<()> {
        if self.settled_rounds[round] {
            return Ok(());
        }
        if self.rounds[round] == self.parts_round {
            self.unsettled_passes += 1;
            return Ok(());
        }
        let passes = self.unsettled_passes;
        let outer = self.reach_from_here();
        let result = run(self);
        let height = self.reached_below(outer);
        result?;
        self.settled_rounds[round] = height == 0 && self.unsettled_passes == passes;
        self.rounds[round] = self.parts_round;
        Ok(())
    }

    /// Whether `test` holds of every element of `set`, in the set's order, up to the first it
    /// fails at or doesn't hold of, as TLC tests them (`SubsetValue.member`). `test` is
    /// membership in a set that reads nothing, so it does the same of an element each time. The
    /// elements of the set that last passed here, in a run that printed nothing and nested no
    /// recursive call, a cached one's height included, pass again and leave nothing behind, so
    /// only the others are tested: the first that fails, or doesn't hold, is the same. A set that
    /// holds a function TLC keeps lazy, or ANY, isn't kept: equal ids say nothing of those.
    pub(crate) fn holds_all(&mut self, pass: usize, set: Id, test: &Member) -> Outcome<bool> {
        let passed = self.passed[pass];
        if passed == set {
            return Ok(true);
        }
        let known = if passed == EMPTY {
            0
        } else {
            self.store.size_of(passed)
        };
        let output_at = self.output.len();
        let outer = self.reach_from_here();
        let mut result = Ok(true);
        let mut at = 0;
        for index in 0..self.store.size_of(set) {
            let element = self.store.element_at(set, index);
            let found = (at..known.min(at + PASSED_WINDOW))
                .find(|&position| self.store.element_at(passed, position) == element);
            if let Some(position) = found {
                if self.program.is_epoch_checked
                    && (test(self, element) != Ok(true) || self.output.len() != output_at)
                {
                    panic!("an element of a set that passed doesn't pass again");
                }
                at = position + 1;
                continue;
            }
            match test(self, element) {
                Ok(true) => {}
                other => {
                    result = other;
                    break;
                }
            }
        }
        let height = self.reached_below(outer);
        if result == Ok(true)
            && height == 0
            && self.output.len() == output_at
            && !self.store.comparison_can_fail(set)
        {
            self.passed[pass] = set;
        }
        result
    }

    pub(crate) fn run_parts(&mut self, parts: &Parts) -> Outcome<()> {
        let outer = self.parts_round;
        self.parts_rounds += 1;
        self.parts_round = self.parts_rounds;
        let result = parts(self);
        self.parts_round = outer;
        result
    }

    pub(crate) fn keeping_slots(&mut self, eval: &Eval, start: u32, end: u32) -> Outcome<Id> {
        match end.saturating_sub(start) {
            0 => return eval(self),
            1 => return self.keeping::<1>(eval, start as usize),
            2 => return self.keeping::<2>(eval, start as usize),
            3 => return self.keeping::<3>(eval, start as usize),
            4 => return self.keeping::<4>(eval, start as usize),
            _ => {}
        }
        let at = self.stack.len();
        self.stack
            .extend_from_slice(&self.locals[start as usize..end as usize]);
        let result = eval(self);
        self.locals[start as usize..end as usize].copy_from_slice(&self.stack[at..]);
        self.stack.truncate(at);
        result
    }

    #[inline(always)]
    fn keeping<const N: usize>(&mut self, eval: &Eval, start: usize) -> Outcome<Id> {
        let kept: [Id; N] = std::array::from_fn(|index| self.locals[start + index]);
        let result = eval(self);
        for (index, value) in kept.into_iter().enumerate() {
            self.locals[start + index] = value;
        }
        result
    }

    pub(crate) fn call_recursive(&mut self, index: usize) -> Outcome<Id> {
        let program = self.program;
        let recursive = program.recursives[index]
            .as_ref()
            .expect("a recursive definition called before its body settled");
        if self.depth >= self.recursion_limit {
            return Err(Bail(TOO_DEEP));
        }
        self.depth += 1;
        self.reach = self.reach.max(self.depth);
        let result = match recursive.table {
            _ if recursive.reads.is_some() => self.call_reading(recursive),
            Some(table) if self.tables[table].is_enabled() => self.call_kept(recursive, table),
            _ => self.evaluate_recursive(recursive),
        };
        self.depth -= 1;
        result
    }

    /// Runs with TLC's registers as before any is set, and gives them back.
    pub(crate) fn without_registers<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let registers = std::mem::take(&mut self.registers);
        self.read_tables.fill_with(ReadTable::default);
        let result = run(self);
        self.registers = registers;
        self.read_tables.fill_with(ReadTable::default);
        result
    }

    #[inline(always)]
    fn next_evaluation(&mut self) -> Evaluation {
        self.evaluations += 1;
        Evaluation {
            number: self.evaluations,
            begun_at: self.registers.changes,
        }
    }

    /// Begins evaluating the actions from a state, or the initial predicate, as TLC does anew.
    pub(crate) fn begin_evaluation(&mut self) {
        self.evaluation = (self.next_evaluation(), Evaluation::NONE);
    }

    /// Evaluates a predicate as TLC does anew, within the evaluation that runs, if any does.
    #[inline(always)]
    pub(crate) fn evaluate_anew<T>(&mut self, evaluate: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.evaluation;
        self.evaluation = (self.next_evaluation(), outer.0);
        let result = evaluate(self);
        self.evaluation = outer;
        result
    }

    /// Calls a definition that reads a register. What an earlier call gave stands while no
    /// register it read has changed. Past a change the call is evaluated again. Where it gives
    /// another value, TLC gives that one too, unless it may have kept the earlier one, as it does
    /// for the rest of an evaluation that has read it (`LazyValue`, `FcnLambdaValue`). The engine
    /// doesn't tell where TLC does, so it stops there.
    #[inline(never)]
    fn call_reading(&mut self, recursive: &Recursive) -> Outcome<Id> {
        let Some((table, reads)) = &recursive.reads else {
            unreachable!("a definition that reads no register");
        };
        let mut read = [0; 6];
        for (index, &key) in recursive.keys.iter().enumerate() {
            read[index] = self.read_key(key);
        }
        let keys = &read[..recursive.keys.len()];
        let changed = self.registers.last_change(reads);
        let (Evaluation { number, begun_at }, outer) = self.evaluation;
        let (evaluation, outer) = (number, outer.number);
        let table_changes = self.registers.changes;
        let calls = &mut self.read_tables[*table];
        let kept_from = *calls.begun_at.get_or_insert(table_changes);
        // What the evaluation read may be forgotten, and what TLC may have kept from its start.
        if calls.emptied_in.is_some_and(|begun| evaluation <= begun)
            && (reads.tells_run || changed > begun_at)
            || reads.may_be_kept && calls.has_forgotten && (reads.tells_run || changed > kept_from)
        {
            return Err(Bail(REGISTER_CHANGED));
        }
        let mut known = None;
        if let Some(entry) = self.read_tables[*table].get(keys) {
            let is_read = entry.note_read(evaluation, outer);
            if entry.outdated_in == evaluation {
                return Err(Bail(REGISTER_CHANGED));
            }
            if entry.changed == changed && (!reads.tells_run || entry.evaluation == evaluation) {
                let (value, height) = (entry.value, entry.height);
                // TLC calls the operator again, as deep as it went where it was kept.
                return self.reach_cached(height).map(|()| value);
            }
            known = Some((*entry, is_read));
        }
        let output_at = self.output.len();
        let reached = self.reach_from_here();
        let value = self.evaluate_recursive(recursive);
        let height = self.reached_below(reached);
        let mut read_in = [evaluation; 2];
        let mut outdated_in = NO_EVALUATION;
        if let Some((known, (is_read, is_read_outside))) = known {
            read_in = known.read_in;
            outdated_in = known.outdated_in;
            if value != Ok(known.value) {
                if is_read || reads.may_be_kept {
                    return Err(Bail(REGISTER_CHANGED));
                }
                if is_read_outside {
                    outdated_in = outer;
                }
            }
        }
        if let Ok(value) = value
            && self.output.len() == output_at
            && value != self.kept_lazy_function
        {
            self.read_tables[*table].set(
                keys,
                ReadEntry {
                    value,
                    height,
                    changed,
                    evaluation,
                    read_in,
                    outdated_in,
                },
                self.evaluations,
            );
        }
        value
    }

    #[inline(never)]
    fn call_kept(&mut self, recursive: &Recursive, table: usize) -> Outcome<Id> {
        let mut read = [0; 6];
        for (index, &key) in recursive.keys.iter().enumerate() {
            read[index] = self.read_key(key);
        }
        let keys = &read[..recursive.keys.len()];
        let (known, height) = self.tables[table].find(keys);
        if known != EMPTY {
            // TLC calls the operator again, as deep as it went where it was kept.
            return self.reach_cached(height).map(|()| known);
        }
        let output_at = self.output.len();
        let outer = self.reach_from_here();
        let value = self.evaluate_recursive(recursive);
        let height = self.reached_below(outer);
        if let Ok(value) = value
            && self.output.len() == output_at
            && value != self.kept_lazy_function
        {
            self.tables[table].set_with_height(keys, value, height);
        }
        value
    }

    #[inline(always)]
    fn evaluate_recursive(&mut self, recursive: &Recursive) -> Outcome<Id> {
        if let Some(budget) = self.program.evaluation_budget
            && self.program.evaluations.fetch_add(1, Ordering::Relaxed) >= budget
        {
            return Err(Bail(EVALUATIONS_SPENT));
        }
        self.keeping_slots(&recursive.body, recursive.slot_start, recursive.slot_end)
    }

    /// Stops an evaluation that would warn where an atom's warnings aren't collected.
    #[inline(always)]
    pub(crate) fn guard_atom_warning(&mut self) -> Outcome<()> {
        if self.guarding_atom_warnings {
            self.has_atom_warned = true;
            return Err(Bail(crate::compile::ATOM_WARNING));
        }
        Ok(())
    }

    pub(crate) fn within_recursion<T>(
        &mut self,
        calls: u32,
        run: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let limit = self.recursion_limit;
        self.recursion_limit = limit.min(self.depth.saturating_add(calls));
        let result = run(self);
        self.recursion_limit = limit;
        result
    }

    pub(crate) fn nested(&mut self, run: impl FnOnce(&mut Self) -> Outcome<()>) -> Outcome<()> {
        if self.depth >= self.recursion_limit {
            return Err(Bail(TOO_DEEP));
        }
        self.depth += 1;
        self.reach = self.reach.max(self.depth);
        let result = run(self);
        self.depth -= 1;
        result
    }

    pub(crate) fn recursive_domain(&self, index: usize) -> Member {
        self.program.recursives[index]
            .as_ref()
            .and_then(|recursive| recursive.domain.clone())
            .expect("a recursive function without its domain")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cached_results_and_fingerprints_follow_the_overlay_that_interned_them() {
        let base = Arc::new(Store::new());
        let bound = base.value_count() as Id;
        let program = Program::default();
        let mut machine = Machine::new(&program, Store::overlay(Arc::clone(&base)));
        let old = machine.store.tuple_of(&[tla_values::store::TRUE]);
        let hash = machine
            .fingerprints
            .get_state(&machine.store, &[old], &[0])
            .unwrap();
        machine.tlc_caches.insert((0, hash), old);
        machine
            .tlc_caches
            .insert((1, hash), tla_values::store::TRUE);

        machine.store.detach();
        machine.forget_from(bound);
        machine.store.attach(base);
        let new = machine.store.tuple_of(&[tla_values::store::FALSE]);
        assert_eq!(new, old);
        assert_ne!(
            machine
                .fingerprints
                .get_state(&machine.store, &[new], &[0])
                .unwrap(),
            hash
        );
        assert_eq!(machine.tlc_caches.get(&(0, hash)), None);
        assert_eq!(
            machine.tlc_caches.get(&(1, hash)),
            Some(&tla_values::store::TRUE)
        );
    }

    #[test]
    fn packs_the_heights_of_names_apart() {
        for (count, radix) in [(1, 4096), (2, 64), (3, 16), (4, 8), (5, 5)] {
            let mut packed = std::collections::HashSet::new();
            let total = u32::pow(radix, count);
            for number in 0..total {
                let heights = (0..count).map(|place| number / radix.pow(place) % radix);
                let word = pack_heights(heights).expect("a number for heights this low");
                assert!((0..=4096).contains(&word) && packed.insert(word));
            }
            let high = (0..count).map(|place| if place == 0 { radix } else { 0 });
            assert_eq!(pack_heights(high), None);
        }
    }

    // Two names, each the number the state's variable gives with as many nested calls as the
    // other half of the state says, and an expression that reads the second only where the first
    // is even, one call deeper than itself.
    #[test]
    fn tables_keyed_by_names_that_recursed_answer_as_an_evaluation_does() {
        use std::sync::atomic::AtomicUsize;

        fn nest(machine: &mut Machine<'_>, calls: u32, value: Id) -> Outcome<Id> {
            if calls == 0 {
                return Ok(value);
            }
            let mut result = Ok(value);
            machine.nested(|machine| {
                result = nest(machine, calls - 1, value);
                result.map(|_| ())
            })?;
            result
        }
        fn number(machine: &Machine<'_>, variable: usize) -> i64 {
            i64::from(machine.store.int_of(machine.cur[variable]))
        }

        let evaluations = Arc::new(AtomicUsize::new(0));
        let name = |variable: usize| BoundName {
            keys: [variable, variable + 1]
                .map(|variable| Key::Current(variable as u32))
                .into(),
            inner: Arc::new(move |machine: &mut Machine<'_>| {
                let calls = number(machine, variable + 1) as u32;
                let value = machine.cur[variable];
                nest(machine, calls, value)
            }),
        };
        let read = |machine: &mut Machine<'_>, index: usize| {
            let program = machine.program;
            let bound = &program.bindings[index];
            let keys: [Key; 2] = [bound.keys[0], bound.keys[1]];
            machine.binding(index, &keys, &bound.inner)
        };
        let counted = Arc::clone(&evaluations);
        let inner: Eval = Arc::new(move |machine: &mut Machine<'_>| {
            counted.fetch_add(1, Ordering::Relaxed);
            let first = read(machine, 0)?;
            let first = i64::from(machine.store.int_of(first));
            if first % 2 != 0 {
                return machine.store.int(first);
            }
            let mut second = Ok(EMPTY);
            machine.nested(|machine| {
                second = read(machine, 1);
                second.map(|_| ())
            })?;
            let second = i64::from(machine.store.int_of(second?));
            machine.store.int(first * 10 + second)
        });
        let program = Program {
            width: 4,
            memo_tables: vec![(2, false)],
            bindings: vec![name(0), name(2)],
            ..Program::default()
        };
        let mut machines = [0, 1].map(|_| {
            let mut store = Store::new();
            store.reset(std::iter::empty::<&[u16]>());
            Machine::new(&program, store)
        });
        let keys = [ThroughKey::Binding(0, true), ThroughKey::Binding(1, true)];
        let mut random = JavaRandom::seeded(7);
        let mut below = |bound: i32| i64::from(random.next_int(bound));
        let mut failures = 0;
        let mut spent = [0; 2];
        for _ in 0..4_000 {
            let heights = [0, 1, 2, 5, 63, 64, 2_990, 2_999, 3_000];
            let state = [
                below(4),
                heights[below(9) as usize],
                below(3),
                heights[below(9) as usize],
            ];
            let depth = [0, 0, 1, 9, 2_998][below(5) as usize];
            let answers: Vec<_> = machines
                .iter_mut()
                .enumerate()
                .map(|(index, machine)| {
                    let state = state.map(|value| machine.store.int(value).expect("a number"));
                    machine.set_current(&state, 1);
                    machine.depth = depth;
                    machine.reach = depth;
                    let before = evaluations.load(Ordering::Relaxed);
                    let result = if index == 0 {
                        machine.lookup_through(0, &keys, &inner, &inner)
                    } else {
                        inner(machine)
                    };
                    spent[index] += evaluations.load(Ordering::Relaxed) - before;
                    let reach = result.is_ok().then_some(machine.reach);
                    let value = result.map(|value| machine.store.int_of(value));
                    (value.map_err(|bail| bail.0), reach)
                })
                .collect();
            assert_eq!(answers[0], answers[1], "{state:?} at {depth}");
            failures += usize::from(answers[0].0.is_err());
        }
        assert!((100..3_900).contains(&failures), "{failures}");
        assert!(spent[0] * 10 < spent[1] * 9, "{spent:?}");
    }

    #[test]
    fn a_machine_starts_with_only_its_programs_empty_tables() {
        let program = Program {
            memo_tables: vec![(1, false), (3, true)],
            ..Program::default()
        };
        let mut store = Store::new();
        store.reset(std::iter::empty::<&[u16]>());
        let mut machine = Machine::new(&program, store);
        let table = machine.tables[0].width();
        machine.tables[0].set(&[7], 9);
        assert_eq!(table, 1);
        let mut store = Store::new();
        store.reset(std::iter::empty::<&[u16]>());
        let fresh = Machine::new(&program, store);
        let statistics = fresh.memo_statistics();
        assert_eq!(
            statistics
                .iter()
                .map(|table| (table.width, table.size, table.lookups))
                .collect::<Vec<_>>(),
            [(1, 0, 0), (3, 0, 0)]
        );
    }
}
