//! TLC's random simulation (`-simulate`), as `Simulator` and `SimulationWorker` run it on one
//! worker: from an initial state drawn at random, each step tries TLC's actions from one drawn at
//! random, striding by a prime drawn at random, until one has successors, and goes on to one of
//! them drawn at random, until the trace is as deep as `-depth` or deadlocks. Every successor is
//! checked against the invariants as it is generated. The draws follow TLC's `RandomGenerator`
//! call for call, so a run with the same seed takes the same traces.

use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError, mpsc};
use std::time::Duration;

use crate::debug::GenerationStep;
use tla_ir::Ir;
use tla_values::print::is_printable;
use tla_values::random::{JavaRandom, next_prime};
use tla_values::store::Outcome;
use tla_values::{Bail, Id, NESTING_STACK_BYTES, Store};

use crate::clock::Instant;
use crate::compile::{Compiler, DIAMETER_SLOT, LEVEL_SLOT, NEXT_LEVEL_SLOT};
use crate::context::{EngineContext, first_failing_changed, holds, holds_all, holds_all_changed};
use crate::machine::{Generate, Machine, Prints, Registers, UNASSIGNED};
use crate::search::{
    ErrorSite, Reporter, SearchOutcome, Settings, StopCounts, Violation, ViolationKind,
    chosen_values, describe, is_engine_limit, is_noted_failure, report_printed, start,
    startup_values,
};

// TLC reports its progress every minute (`TLCGlobals.progressInterval`).
const PROGRESS_INTERVAL: Duration = Duration::from_secs(60);

const CANCEL_INTERVAL: Duration = Duration::from_millis(100);

struct Worked {
    generated: u64,
    traces: u64,
    lengths: Vec<u32>,
    is_stopped: bool,
    is_noisy: bool,
}

const VIOLATED: &str = "a simulation's violation";

const ACTION_VIOLATED: &str = "a simulation's action property violation";

const FAILED: &str = "a simulation's failure";
const UNSATISFIED: &str = "no initial state in the model";

const INCOMPLETE_INITIAL: &str = "a simulation's incomplete initial state";

// A successor the next-state relation leaves incomplete, which TLC's simulator reports otherwise
// than a failure evaluating the model.
const INCOMPLETE_SUCCESSOR: &str = "a successor that isn't complete";

pub(crate) const GENERATED_CASE: &str = "probabilistic evaluation of a CASE action";
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SuccessorFailure {
    Incomplete,
    GeneratedCase,
}

#[derive(Clone, Copy, Debug)]
pub struct Simulation {
    /// How many traces to generate (`-simulate num=`), or none for no end.
    pub traces: Option<u64>,
    /// The most steps a trace takes (`-depth`), `i32::MAX` for `-depth -1`.
    pub depth: i32,
    /// The seed (`-seed`), and how many draws to skip after seeding (`-aril`).
    pub seed: i64,
    pub aril: i64,
    /// Whether TLC generates (`-generate`): its walk of an action stops at the first successor it
    /// keeps, trying the disjuncts and the bindings in an order it draws (`Tool.probabilistic`).
    pub is_generated: bool,
    /// The name of the initial predicate TLC records as an initial state's action, and where it
    /// is written, where the caller knows them.
    pub initial_action: Option<(tla_ir::TextId, tla_ir::SourceRange)>,
    pub is_walked: bool,
}

/// `initial` indexes the initial states in model order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Walk {
    pub initial: usize,
    pub steps: Vec<WalkStep>,
}

/// `kept` counts retained successors of the last attempted action.
/// `chosen` indexes those successors, or is `None` at trace end.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WalkStep {
    /// Worker and set-enumeration RNG states before the first action of a generated step.
    pub generators: Option<(u64, u64)>,
    pub tried: Vec<usize>,
    pub kept: usize,
    pub chosen: Option<usize>,
}

pub enum SimulationOutcome {
    /// TLC stops before it computes the initial states, as the search reports it.
    Started(Box<SearchOutcome>),
    /// The engine doesn't follow TLC, for this reason.
    Declined(String),
    Simulated(Box<Simulated>),
    /// The initial predicate gave this many states and the constraints kept none, which
    /// `Simulator.simulate` reports as an error once it has checked each (`TLC_NO_STATES_SATISFYING_INIT`,
    /// or `..._AND_CONSTRAINT` where it gave some).
    Unsatisfied {
        generated: u64,
    },
    /// An initial state the initial predicate left without a value for some variable, which
    /// `Simulator.simulate` reports once it has counted the initial states and checked those
    /// before it (`TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL`).
    InitialIncomplete {
        state: Vec<Id>,
        holds_collapsed: bool,
        store: Box<Store>,
    },
}

pub struct Simulated {
    /// How many initial states the initial predicate gave, and how many of them are in the model.
    pub initial_generated: u64,
    pub initial_states: u64,
    /// The states TLC counts as checked: every initial state and every successor.
    pub generated: u64,
    pub traces: u64,
    /// The mean (low 32 bits) and the sum of squared deviations (high 32 bits) of the lengths of
    /// the traces that ended without a violation, as TLC keeps them (Welford's algorithm).
    pub lengths: i64,
    /// The first violation, whose trace TLC prints: of an initial state, an invariant, or a
    /// deadlock; or where TLC failed evaluating the model (`ViolationKind::Error`).
    pub violation: Option<Box<Violation>>,
    /// The position in the model's actions of the action whose successors TLC failed to compute,
    /// where it failed in the next states.
    pub failed_action: Option<u32>,
    pub successor_failure: Option<SuccessorFailure>,
    /// `None` if recording was disabled or exceeded the step limit.
    pub walks: Option<Vec<Walk>>,
}

/// Folds the length of a trace into TLC's packed mean and squared deviations, the `traces`-th
/// (`SimulationWorkerStatistics.collectPostTrace`), wrapping as Java's ints and longs do.
pub fn add_length(lengths: i64, length: i64, traces: u64) -> i64 {
    let mean = (lengths & 0xFFFF_FFFF) as i32;
    let squares = ((lengths as u64) >> 32) as i64;
    let delta = length.wrapping_sub(i64::from(mean));
    let mean = mean.wrapping_add((delta / traces.max(1) as i64) as i32);
    let squares = squares.wrapping_add(delta.wrapping_mul(length.wrapping_sub(i64::from(mean))));
    squares.wrapping_shl(32) | (i64::from(mean) & 0xFFFF_FFFF)
}

// How many values, or words of their parts, the store takes on before the simulation lets go of
// those of the traces it finished.
const RELEASED_VALUES: usize = 1 << 20;
const RELEASED_WORDS: usize = 1 << 24;

#[cfg(test)]
thread_local! {
    static TEST_RELEASES_ALWAYS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn release_limits() -> (usize, usize) {
    #[cfg(test)]
    if TEST_RELEASES_ALWAYS.with(std::cell::Cell::get) {
        return (0, 0);
    }
    (RELEASED_VALUES, RELEASED_WORDS)
}

struct Path {
    width: usize,
    length: usize,
    ids: Vec<Id>,
    actions: Vec<u32>,
}

impl Path {
    fn new(initial: &[Id]) -> Path {
        Path {
            width: initial.len(),
            length: 1,
            ids: initial.to_vec(),
            actions: Vec::new(),
        }
    }

    fn state(&self, position: usize) -> &[Id] {
        &self.ids[position * self.width..(position + 1) * self.width]
    }

    fn last(&self) -> &[Id] {
        self.state(self.length - 1)
    }

    fn push(&mut self, state: &[Id], action: u32) {
        self.ids.extend_from_slice(state);
        self.actions.push(action);
        self.length += 1;
    }
}

struct Stopped {
    kind: ViolationKind,
    states: Vec<Vec<Id>>,
    labels: Vec<Option<u32>>,
    registers: Registers,
}

/// A completed trace as `SimulationWorker.getTrace` returns it to its file writer.
pub struct FinishedTrace<'s> {
    pub worker: usize,
    pub number: u64,
    pub store: &'s Store,
    pub startup_values: &'s [Id],
    pub startup_random: u64,
    pub holds_collapsed: bool,
    pub states: Vec<(Option<u32>, &'s [Id])>,
}

pub type TraceWriter<'w> = dyn Fn(FinishedTrace<'_>) -> Outcome<()> + Sync + 'w;

/// Simulates the model the IR describes as TLC does on one worker. It runs compiled closures,
/// which recurse with the expressions and values, so its caller runs it on a thread with a deep
/// stack.
pub fn simulate(
    ir: &Ir,
    settings: &Settings,
    simulation: &Simulation,
    reporter: &mut dyn Reporter,
) -> SimulationOutcome {
    simulate_with_files(ir, settings, simulation, reporter, None)
}

pub fn simulate_with_files(
    ir: &Ir,
    settings: &Settings,
    simulation: &Simulation,
    reporter: &mut dyn Reporter,
    writer: Option<&TraceWriter<'_>>,
) -> SimulationOutcome {
    let model = &ir.model;
    let ranked: Vec<Vec<u16>> = (0..ir.ranked_count)
        .map(|text| ir.get_text_units(text))
        .collect();
    let mut is_defer_legacy = false;
    let (context, program, store, is_diameter_read) = loop {
        let mut store = Store::new();
        store.reset(ranked.iter().map(Vec::as_slice));
        store.freeze_string_order();
        let mut compiler = Compiler::new(ir, &mut store, settings.compile);
        if let Some(observer) = reporter.debugger() {
            compiler.set_debugger(observer);
        }
        compiler.workers = settings.workers;
        compiler.is_native = true;
        compiler.terse_printer = settings.terse_printer.clone();
        compiler.simulation = Some(*simulation);
        compiler.is_defer_legacy = is_defer_legacy;
        let context = EngineContext::build(&mut compiler, ir);
        if compiler.has_unsupported_deferred {
            is_defer_legacy = true;
            continue;
        }
        let context = match context {
            Ok(context) => context,
            Err(error) => return SimulationOutcome::Declined(describe(error)),
        };
        let is_diameter_read = compiler.is_simulated_diameter_read;
        break (context, compiler.finish(), store, is_diameter_read);
    };
    let Some(actions) = context.actions.as_ref() else {
        return SimulationOutcome::Declined("a next-state relation without TLC's actions".into());
    };
    let mut machine = Machine::new(&program, store);
    // TLCGet("diameter") is 0 on TLC's main thread, which checks the assumptions and computes
    // the initial states.
    match machine.store.int(0) {
        Ok(zero) => machine.set_slot(DIAMETER_SLOT, zero),
        Err(Bail(reason)) => return SimulationOutcome::Declined(reason.into()),
    }
    machine.simulation.is_simulated = true;
    if let Err(outcome) = start(&mut machine, &context, settings, reporter, None) {
        return SimulationOutcome::Started(outcome);
    }
    machine.startup_random = machine.random.state();
    // What TLCGet reads of the run once TLC's simulator runs: the record of each action, by the
    // state it made.
    let records = match action_records(ir, &mut machine.store, simulation) {
        Ok(records) => records,
        Err(Bail(reason)) => return SimulationOutcome::Declined(reason.into()),
    };
    machine.simulation = crate::machine::SimulationRun {
        is_running: true,
        is_simulated: true,
        is_endless: simulation.traces.is_none(),
        action: Some(records.unknown),
        action_names: records.names.clone(),
        started: Some(Instant::now()),
        ..crate::machine::SimulationRun::default()
    };
    let live = (!model.live_formula.is_empty()).then(|| {
        model
            .live_properties
            .iter()
            .map(|property| crate::search::to_terms(&property.formula))
            .collect()
    });
    let mut run = Run::new(
        &context,
        reporter,
        simulation,
        Traits {
            is_diameter_read,
            order: ir.tlc_order.iter().map(|&index| index as usize).collect(),
            check_deadlock: model.check_deadlock,
            records,
            live,
        },
        settings.workers.max(1),
    );
    run.trace_writer = writer;
    let result = run.run(&mut machine, actions);
    machine.disable_debugger();
    let initial = match result {
        Ok(initial) => initial,
        Err(Bail(FAILED)) => (run.generated, run.kept),
        Err(Bail(UNSATISFIED)) => {
            return SimulationOutcome::Unsatisfied {
                generated: run.generated,
            };
        }
        Err(Bail(INCOMPLETE_INITIAL)) => {
            let state = run
                .incomplete_initial
                .take()
                .expect("the incomplete initial state");
            return SimulationOutcome::InitialIncomplete {
                state,
                holds_collapsed: machine.program.holds_collapsed(),
                store: Box::new(std::mem::replace(&mut machine.store, Store::new())),
            };
        }
        Err(Bail(reason)) => return SimulationOutcome::Declined(reason.into()),
    };
    let violation = match run.stopped.take() {
        Some(stopped) => {
            if machine.store.has_unordered_strings() {
                return SimulationOutcome::Declined(
                    "unsupported: a violation's trace after ToString ranked strings".into(),
                );
            }
            let Ok(startup) = startup_values(&mut machine, &context) else {
                return SimulationOutcome::Declined(
                    "unsupported: the startup's values of a violation's trace".into(),
                );
            };
            let chosen = chosen_values(&mut machine, &context);
            Some(Box::new(Violation {
                chosen,
                kind: stopped.kind,
                states: stopped.states,
                labels: stopped.labels,
                counts: StopCounts::default(),
                holds_collapsed: machine.program.holds_collapsed(),
                store: std::mem::replace(&mut machine.store, Store::new()),
                startup,
                startup_random: machine.startup_random,
                random: None,
                symmetry: None,
                registers: stopped.registers,
                possible: Vec::new(),
                fingerprints: Default::default(),
                added: None,
                accepted: None,
            }))
        }
        None => None,
    };
    SimulationOutcome::Simulated(Box::new(Simulated {
        initial_generated: initial.0,
        initial_states: initial.1,
        generated: run.generated,
        traces: run.traces,
        lengths: run.lengths,
        violation,
        failed_action: run.failed_action,
        successor_failure: run.successor_failure,
        walks: (simulation.is_walked && run.walked <= crate::MAX_COVERAGE_STEPS)
            .then(|| std::mem::take(&mut run.walks)),
    }))
}

#[derive(Clone)]
struct Traits {
    is_diameter_read: bool,
    order: Vec<usize>,
    check_deadlock: bool,
    records: ActionRecords,
    live: Option<Vec<Vec<tla_live::Term>>>,
}

struct Run<'r, 'c> {
    context: &'c EngineContext,
    reporter: &'r mut dyn Reporter,
    simulation: &'c Simulation,
    trace_writer: Option<&'c TraceWriter<'c>>,
    release_limits: (usize, usize),
    is_diameter_read: bool,
    order: Vec<usize>,
    check_deadlock: bool,
    generated: u64,
    traces: u64,
    lengths: i64,
    // SimulationWorker starts with the known initials; ExplorationWorker adds each trace's new initials.
    exploration_initials: Vec<Vec<Id>>,
    next_states: Vec<Vec<Id>>,
    deferred: Vec<Option<crate::machine::DeferredCall>>,
    stopped: Option<Stopped>,
    violated: (Vec<Id>, usize),
    failing: Option<(Option<ErrorSite>, Vec<Id>)>,
    failed_action: Option<u32>,
    incomplete: Option<Vec<Id>>,
    successor_failure: Option<SuccessorFailure>,
    kept: u64,
    progressed: Instant,
    records: ActionRecords,
    walking: u32,
    incomplete_initial: Option<Vec<Id>>,
    live: Option<Vec<Vec<tla_live::Term>>>,
    workers: usize,
    tally: Option<(&'c Tally, usize)>,
    lengths_kept: Vec<u32>,
    walks: Vec<Walk>,
    walked: usize,
}

impl<'r, 'c> Run<'r, 'c> {
    fn new(
        context: &'c EngineContext,
        reporter: &'r mut dyn Reporter,
        simulation: &'c Simulation,
        traits: Traits,
        workers: usize,
    ) -> Run<'r, 'c> {
        Run {
            context,
            reporter,
            simulation,
            trace_writer: None,
            release_limits: release_limits(),
            is_diameter_read: traits.is_diameter_read,
            order: traits.order,
            check_deadlock: traits.check_deadlock,
            generated: 0,
            traces: 0,
            lengths: 0,
            exploration_initials: Vec::new(),
            next_states: Vec::new(),
            deferred: Vec::new(),
            stopped: None,
            violated: (Vec::new(), 0),
            failing: None,
            failed_action: None,
            incomplete: None,
            successor_failure: None,
            kept: 0,
            progressed: Instant::now(),
            records: traits.records,
            walking: 0,
            incomplete_initial: None,
            live: traits.live,
            workers,
            tally: None,
            lengths_kept: Vec::new(),
            walks: Vec::new(),
            walked: 0,
        }
    }

    fn traits(&self) -> Traits {
        Traits {
            is_diameter_read: self.is_diameter_read,
            order: self.order.clone(),
            check_deadlock: self.check_deadlock,
            records: self.records.clone(),
            live: self.live.clone(),
        }
    }
}

struct Tally {
    traces: AtomicU64,
    lengths: AtomicI64,
    generated: Vec<Padded<AtomicU64>>,
    stop: AtomicBool,
}

#[repr(align(128))]
struct Padded<T>(T);

struct WorkerReporter<'t> {
    stop: &'t AtomicBool,
    is_noisy: bool,
}

impl WorkerReporter<'_> {
    fn note_noise(&mut self) {
        self.is_noisy = true;
        self.stop.store(true, Ordering::Relaxed);
    }
}

impl Reporter for WorkerReporter<'_> {
    fn initial_states_started(&mut self) {}
    fn initial_states_progress(&mut self, _count: u64) {
        self.note_noise();
    }
    fn initial_states(&mut self, _generated: u64, _distinct: u64) {}
    fn progress(&mut self, _generated: u64, _distinct: u64, _queued: u64, _depth: u64) {}
    fn print(&mut self, _store: &Store, _prints: &Prints) {
        self.note_noise();
    }
    fn warning(&mut self, _warning: &crate::RuntimeWarning) {
        self.note_noise();
    }
    fn is_cancelled(&self) -> bool {
        self.stop.load(Ordering::Relaxed)
    }
}

/// Folds the lengths of the traces several workers finished into TLC's packed mean and squared
/// deviations as TLC's workers do when each always has a trace under way and they finish theirs
/// in turn: the k-th trace finished then folds in as the `min(k - 1 + workers, all)`-th, since
/// each worker counts a trace as it starts it (`collectPreTrace`) and folds its length in with
/// the count so far (`collectPostTrace`). TLC's own order races; this is the one it takes where
/// the traces take as long.
pub fn merge_lengths(lengths: &[Vec<u32>]) -> i64 {
    let workers = lengths.len() as u64;
    let all: u64 = lengths.iter().map(|lengths| lengths.len() as u64).sum();
    let longest = lengths.iter().map(Vec::len).max().unwrap_or(0);
    let mut merged = 0;
    let mut finished = 0;
    for round in 0..longest {
        for &length in lengths.iter().filter_map(|lengths| lengths.get(round)) {
            finished += 1;
            let count = (finished - 1 + workers).min(all);
            merged = add_length(merged, i64::from(length), count);
        }
    }
    merged
}

// TLC's record of each action (`RecordValue(Action)`), which TLCGet("action") gives of the state
// it made, as the store holds it: none where the engine doesn't know it.
#[derive(Clone)]
struct ActionRecords {
    initial: Option<Id>,
    actions: Vec<Option<Id>>,
    // `Action.UNKNOWN`'s, of the state TLC builds as it computes the initial states and of none.
    unknown: Id,
    names: Vec<Id>,
}

// `RecordValue(Action)`: the action's name and where it is written (`RecordValue(Location)`); an
// action TLC split from an operator with parameters has its context too, which isn't followed.
fn action_records(ir: &Ir, store: &mut Store, simulation: &Simulation) -> Outcome<ActionRecords> {
    let text =
        |store: &mut Store, text: &str| store.str(&text.encode_utf16().collect::<Vec<u16>>());
    let record = |store: &mut Store, name: &str, range: [i32; 4], module: &str| -> Outcome<Id> {
        let location_keys = ["beginLine", "beginColumn", "endLine", "endColumn", "module"]
            .map(|key| text(store, key));
        let mut location_values = Vec::with_capacity(5);
        for bound in range {
            location_values.push(store.int(i64::from(bound))?);
        }
        location_values.push(text(store, module));
        let location = store.function_of(&location_keys, &location_values)?;
        let keys = [text(store, "name"), text(store, "location")];
        let values = [text(store, name), location];
        store.function_of(&keys, &values)
    };
    let unknown = record(store, "UnnamedAction", [0; 4], "--TLA+ BUILTINS--")?;
    let initial = match simulation.initial_action {
        Some((name, range)) => Some(record(
            store,
            &ir.texts[name as usize],
            [
                range.start_line,
                range.start_column,
                range.end_line,
                range.end_column,
            ],
            &ir.texts[range.module as usize],
        )?),
        None => None,
    };
    let mut actions = Vec::with_capacity(ir.model.actions.len());
    let mut names = Vec::with_capacity(ir.model.actions.len());
    for action in &ir.model.actions {
        let name = &ir.texts[action.name as usize];
        names.push(text(store, name));
        // An action of no operator has no parameters; one of an operator a LET defines names
        // the values of its parameters in its label.
        let has_parameters = match action.definition {
            None => ir.texts[action.label as usize].contains('('),
            Some(definition) => !matches!(
                &ir.nodes.arena[ir.definitions[definition as usize] as usize].kind,
                tla_ir::NodeKind::Definition(definition)
                    if matches!(&definition.form, tla_ir::DefinitionForm::Operator(params) if params.is_empty())
            ),
        };
        actions.push(match action.location {
            Some(range) if !has_parameters => Some(record(
                store,
                name,
                [
                    range.start_line,
                    range.start_column,
                    range.end_line,
                    range.end_column,
                ],
                &ir.texts[range.module as usize],
            )?),
            _ => None,
        });
    }
    Ok(ActionRecords {
        initial,
        actions,
        unknown,
        names,
    })
}

impl Run<'_, '_> {
    fn flush(&mut self, machine: &mut Machine<'_>) {
        for printed in &std::mem::take(&mut machine.output) {
            report_printed(self.reporter, &machine.store, printed);
        }
    }

    fn run(&mut self, machine: &mut Machine<'_>, actions: &[crate::Step]) -> Outcome<(u64, u64)> {
        let context = self.context;
        let width = context.width;
        let unassigned = vec![UNASSIGNED; width];
        machine.set_current(&unassigned, 0);
        machine.set_next(&unassigned);
        machine.reset_assigned();
        let zero = machine.store.int(0)?;
        machine.set_slot(LEVEL_SLOT, zero);
        // `Tool.getInitStates`: every state the initial predicate gives, in its order, whether
        // or not it assigns every variable; the simulator checks that only as it goes through
        // them below.
        let mut initial = Vec::new();
        machine.begin_evaluation();
        let generation = machine.begin_generation(true);
        let walked = (context.init)(machine, &mut |machine: &mut Machine<'_>| {
            machine.deferred = None;
            if let Some(debugger) = machine.debugger() {
                debugger.state(&machine.live(), machine.current(), &[]);
            }
            initial.push(machine.current().to_vec());
            Ok(())
        });
        if let Err(bail) = walked {
            return Err(self.note_failure(machine, bail, ErrorSite::Init, Vec::new(), Vec::new()));
        }
        drop(generation);
        self.flush(machine);
        self.generated = initial.len() as u64;
        machine.simulation.generated = self.generated;
        machine.simulation.action = self.records.initial;
        self.reporter.initial_states_progress(self.generated);
        let one = machine.store.int(1)?;
        let mut states = Vec::new();
        for state in &initial {
            // `Tool.isGoodState`: the first state without a value for some variable stops the
            // run, after the states before it are checked against the invariants and the
            // constraints.
            if state.contains(&UNASSIGNED) {
                self.incomplete_initial = Some(state.clone());
                return Err(Bail(INCOMPLETE_INITIAL));
            }
            let epoch = machine.next_epoch();
            machine.set_current(state, epoch);
            machine.set_slot(LEVEL_SLOT, one);
            for (position, invariant) in context.initial_invariants.iter().enumerate() {
                let owner = context.initial_invariant_owners[position];
                let holds = match holds(machine, invariant) {
                    Ok(holds) => holds,
                    Err(bail) => {
                        let site = ErrorSite::InitialInvariant(owner as u32);
                        return Err(self.note_failure(
                            machine,
                            bail,
                            site,
                            vec![state.clone()],
                            Vec::new(),
                        ));
                    }
                };
                if !holds {
                    if let Some(sites) = &context.debug_sites {
                        sites.invariants[owner].violation(machine, true);
                    }
                    self.flush(machine);
                    self.stopped = Some(Stopped {
                        kind: ViolationKind::InitialInvariant(owner),
                        states: vec![state.clone()],
                        labels: Vec::new(),
                        registers: machine.registers.clone(),
                    });
                    return Ok((self.generated, 0));
                }
            }
            let mut is_in_model = true;
            for constraint in &context.constraints {
                is_in_model = holds(machine, &constraint.eval).map_err(decline_failure)?;
                if !is_in_model {
                    break;
                }
            }
            self.flush(machine);
            if is_in_model {
                states.push(state.clone());
            }
        }
        if states.is_empty() {
            return Err(Bail(UNSATISFIED));
        }
        machine.set_slot(LEVEL_SLOT, zero);
        let kept = states.len() as u64;
        self.kept = kept;
        self.reporter.initial_states(self.generated, kept);
        if machine
            .debugger()
            .is_some_and(|debugger| debugger.is_terminated())
        {
            return Ok((self.generated, kept));
        }
        // `TLC.process` seeds the generator, skips -aril draws, and draws each worker's seed.
        let simulation = self.simulation;
        let mut seeding = JavaRandom::seeded(simulation.seed as u64);
        for _ in 0..simulation.aril {
            seeding.next_double();
        }
        let seeds: Vec<i64> = (0..self.workers).map(|_| seeding.next_long()).collect();
        if let [seed] = seeds[..] {
            let mut random = JavaRandom::seeded(seed as u64);
            // The worker's thread draws RandomElement from a generator of its own, seeded as the
            // main thread's was (`RandomEnumerableValues`).
            machine.seed_random(0);
            self.generate(machine, actions, &states, &mut random)?;
        } else {
            self.generate_on_workers(machine, actions, &states, &seeds)?;
        }
        Ok((self.generated, kept))
    }

    fn generate(
        &mut self,
        machine: &mut Machine<'_>,
        actions: &[crate::Step],
        states: &[Vec<Id>],
        random: &mut JavaRandom,
    ) -> Outcome<()> {
        let simulation = self.simulation;
        let mut kept = machine.store.extent();
        let mut lazy_function_count = machine.lazy_functions.len();
        let mut keeps_recurring = false;
        let (released_values, released_words) = self.release_limits;
        // The simulation stops at the first violation: TLC's worker goes on as its main thread
        // prints the trace, up to a trace of its own choosing, so only a violation in the last
        // trace leaves counts the caller can report.
        loop {
            self.traces += 1;
            if let Some((tally, _)) = self.tally {
                tally.traces.fetch_add(1, Ordering::Relaxed);
            }
            machine.simulation.traces = self.traces;
            // TLCGet("diameter") on the worker is the number of the trace it generates
            // (`SimulationWorker.getTraceCnt`), up to Java's largest int. The store keeps every
            // integer it makes, so the slot, which keys what the engine caches of the expressions
            // that read it, is set only where the model reads it and the simulation ends: one
            // without end holds no value per trace, and declines a read of the diameter.
            if self.is_diameter_read && simulation.traces.is_some() {
                let diameter = machine.store.int(self.traces.min(i32::MAX as u64) as i64)?;
                machine.set_slot(DIAMETER_SLOT, diameter);
            }
            let is_violated = self
                .simulate_trace(machine, actions, states, random)
                .map_err(|bail| {
                    if bail.0 == FAILED {
                        bail
                    } else {
                        decline_failure(bail)
                    }
                })?;
            if is_violated || machine.registers.is_exit {
                break;
            }
            if simulation
                .traces
                .is_some_and(|traces| self.traces >= traces)
            {
                break;
            }
            // No trace reads the values of another. The first to fill the room stay all the same:
            // what every trace comes to again is among them, with what the caches hold of it, which
            // may cost much to compute. Later ones go, but where the machine keeps one of them.
            let held = machine.store.extent();
            if (held.values() - kept.values() >= released_values
                || held.words() - kept.words() >= released_words)
                && machine.program.debugger.is_none()
                && !(keeps_recurring && machine.release_values(&kept, lazy_function_count))
            {
                keeps_recurring = true;
                kept = held;
                lazy_function_count = machine.lazy_functions.len();
            }
        }
        Ok(())
    }

    // TLC's simulator on several workers (`Simulator.simulate`): each worker, on a thread of its
    // own and an overlay of the store, generates its own traces from its own seed, as the main
    // thread reports their progress. A worker's violation, failure or print races the others',
    // so it declines; otherwise what they generated adds up, whatever their order.
    fn generate_on_workers(
        &mut self,
        machine: &mut Machine<'_>,
        actions: &[crate::Step],
        states: &[Vec<Id>],
        seeds: &[i64],
    ) -> Outcome<()> {
        if machine.keeps_lazy_functions() {
            return Err(Bail(
                "unsupported: a simulation on several workers after the startup kept a function lazy",
            ));
        }
        let base = Arc::new(std::mem::replace(&mut machine.store, Store::new()));
        // Each thread makes its own machine, so that no two threads write to one cache line.
        let origin = Mutex::new(&mut *machine);
        let tally = Tally {
            traces: AtomicU64::new(0),
            lengths: AtomicI64::new(0),
            generated: seeds.iter().map(|_| Padded(AtomicU64::new(0))).collect(),
            stop: AtomicBool::new(false),
        };
        let (context, simulation, traits) = (self.context, self.simulation, self.traits());
        let reporter = &mut *self.reporter;
        let initial = self.generated;
        let (writer, release_limits) = (self.trace_writer, self.release_limits);
        let finished = std::thread::scope(|scope| {
            let (sender, receiver) = mpsc::channel();
            let threads: Vec<_> = seeds
                .iter()
                .enumerate()
                .map(|(worker, &seed)| {
                    let (base, origin) = (base.clone(), &origin);
                    let (sender, tally, traits) = (sender.clone(), &tally, traits.clone());
                    let journal = tla_values::written::current();
                    std::thread::Builder::new()
                        .stack_size(NESTING_STACK_BYTES)
                        .spawn_scoped(scope, move || {
                            let _entered =
                                journal.as_ref().map(tla_values::written::Journal::enter);
                            let mut fork = origin
                                .lock()
                                .unwrap_or_else(PoisonError::into_inner)
                                .fork(Store::overlay(base));
                            if worker != 0 {
                                fork.disable_debugger();
                            }
                            let mut quiet = WorkerReporter {
                                stop: &tally.stop,
                                is_noisy: false,
                            };
                            let mut run =
                                Run::new(context, &mut quiet, simulation, traits, seeds.len());
                            run.trace_writer = writer;
                            run.release_limits = release_limits;
                            run.tally = Some((tally, worker));
                            fork.seed_random(0);
                            let mut random = JavaRandom::seeded(seed as u64);
                            let generated = run.generate(&mut fork, actions, states, &mut random);
                            let is_stopped = generated.is_err()
                                || run.stopped.is_some()
                                || fork.registers.is_exit;
                            if is_stopped {
                                tally.stop.store(true, Ordering::Relaxed);
                            }
                            let worked = Worked {
                                generated: run.generated,
                                traces: run.traces,
                                lengths: std::mem::take(&mut run.lengths_kept),
                                is_stopped,
                                is_noisy: quiet.is_noisy,
                            };
                            let _ = sender.send(());
                            worked
                        })
                        .expect("a simulation worker's thread")
                })
                .collect();
            drop(sender);
            let mut progressed = Instant::now();
            let mut running = threads.len();
            while running > 0 {
                let wait = PROGRESS_INTERVAL
                    .saturating_sub(progressed.elapsed())
                    .min(CANCEL_INTERVAL);
                match receiver.recv_timeout(wait) {
                    Ok(()) => running -= 1,
                    Err(mpsc::RecvTimeoutError::Timeout) => {}
                    Err(mpsc::RecvTimeoutError::Disconnected) => break,
                }
                if reporter.is_cancelled() {
                    tally.stop.store(true, Ordering::Relaxed);
                }
                if running > 0 && progressed.elapsed() >= PROGRESS_INTERVAL {
                    progressed = Instant::now();
                    let generated: u64 = tally
                        .generated
                        .iter()
                        .map(|generated| generated.0.load(Ordering::Relaxed))
                        .sum();
                    reporter.simulation_progress(
                        initial + generated,
                        tally.traces.load(Ordering::Relaxed),
                        tally.lengths.load(Ordering::Relaxed),
                    );
                }
            }
            threads
                .into_iter()
                .map(|thread| {
                    thread
                        .join()
                        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
                })
                .collect::<Vec<Worked>>()
        });
        machine.store = Arc::try_unwrap(base).unwrap_or_else(|_| unreachable!());
        if finished.iter().any(|worked| worked.is_noisy) {
            return Err(Bail(
                "unsupported: a simulation on several workers that prints or warns as it runs",
            ));
        }
        if finished.iter().any(|worked| worked.is_stopped)
            && !machine
                .debugger()
                .is_some_and(|debugger| debugger.is_terminated())
        {
            return Err(Bail(
                "unsupported: a violation, failure or stop in a simulation on several workers, whose workers race to it",
            ));
        }
        for worked in &finished {
            self.generated += worked.generated;
            self.traces += worked.traces;
        }
        let lengths: Vec<Vec<u32>> = finished.into_iter().map(|worked| worked.lengths).collect();
        self.lengths = merge_lengths(&lengths);
        machine.simulation.generated = self.generated;
        machine.simulation.traces = self.traces;
        machine.simulation.lengths = self.lengths;
        Ok(())
    }

    fn simulate_trace(
        &mut self,
        machine: &mut Machine<'_>,
        actions: &[crate::Step],
        initial: &[Vec<Id>],
        random: &mut JavaRandom,
    ) -> Outcome<bool> {
        let is_exploring = machine.program.debugger.is_some();
        if is_exploring {
            if self.exploration_initials.is_empty() {
                self.exploration_initials.extend_from_slice(initial);
            }
            let unassigned = vec![UNASSIGNED; self.context.width];
            machine.set_current(&unassigned, 0);
            machine.set_next(&unassigned);
            machine.reset_assigned();
            let zero = machine.store.int(0)?;
            machine.set_slot(LEVEL_SLOT, zero);
            if let Some(debugger) = machine.debugger() {
                debugger.trace(&machine.live(), Arc::default());
            }
            let one = machine.store.int(1)?;
            {
                machine.begin_evaluation();
                let _generation = machine.begin_generation(true);
                let context = self.context;
                (context.init)(machine, &mut |machine: &mut Machine<'_>| {
                    if machine.current().contains(&UNASSIGNED) {
                        return Err(Bail(
                            "unsupported: an incomplete initial state regenerated by the debugger",
                        ));
                    }
                    machine.set_slot(LEVEL_SLOT, one);
                    let mut in_model = true;
                    for constraint in &context.constraints {
                        if !holds(machine, &constraint.eval).map_err(decline_failure)? {
                            in_model = false;
                            break;
                        }
                    }
                    if in_model {
                        self.exploration_initials.push(machine.current().to_vec());
                    }
                    machine.set_slot(LEVEL_SLOT, zero);
                    self.flush(machine);
                    Ok(())
                })?;
            }
            if let Some(debugger) = machine.debugger()
                && !self.exploration_initials.is_empty()
                && let GenerationStep::Select(i) =
                    debugger.generated(&machine.live(), None, &self.exploration_initials)
                && let Some(state) = self.exploration_initials.get(i).cloned()
            {
                self.exploration_initials.clear();
                self.exploration_initials.push(state);
            }
        }
        let initial = if is_exploring {
            self.exploration_initials.as_slice()
        } else {
            initial
        };
        let start = random.next_index(initial.len());
        let mut path = Path::new(&initial[start]);
        let is_walked = self.simulation.is_walked
            && !is_exploring
            && self.tally.is_none()
            && self.walked <= crate::MAX_COVERAGE_STEPS;
        if is_walked {
            self.walks.push(Walk {
                initial: start,
                steps: Vec::new(),
            });
        }
        machine.simulation.steps.clear();
        let count = actions.len();
        let mut step = 0;
        while step < self.simulation.depth && !machine.registers.is_exit {
            step += 1;
            if machine
                .debugger()
                .is_some_and(|debugger| debugger.is_terminated())
            {
                return Ok(true);
            }
            if self.reporter.is_cancelled() {
                return Err(Bail("unsupported: the caller cancelled the simulation"));
            }
            if self.progressed.elapsed() >= PROGRESS_INTERVAL {
                self.progressed = Instant::now();
                self.reporter
                    .simulation_progress(self.generated, self.traces, self.lengths);
            }
            self.next_states.clear();
            self.deferred.clear();
            machine.deferred = None;
            let predecessors = machine.debugger().map(|debugger| {
                let states: Arc<[_]> = (0..path.length).map(|i| path.state(i).to_vec()).collect();
                debugger.trace(&machine.live(), Arc::clone(&states));
                states
            });
            let current = path.last().to_vec();
            machine.simulation.action = match path.actions.last() {
                Some(&action) => self.records.actions[action as usize],
                None => self.records.initial,
            };
            let level = path.length as i64;
            let level_id = machine.store.int(level)?;
            let next_level_id = machine.store.int(level + 1)?;
            let (mut index, stride) = if is_exploring {
                (0, 1)
            } else {
                (random.next_index(count), next_prime(random) as usize)
            };
            let mut actions_of_states = Vec::new();
            if machine.debugger().is_some() {
                let epoch = machine.next_epoch();
                machine.set_current(&current, epoch);
                machine.set_slot(LEVEL_SLOT, level_id);
                machine.next.fill(UNASSIGNED);
            }
            machine.begin_evaluation();
            let generation = machine.begin_generation(false);
            let generators = (is_walked && self.simulation.is_generated)
                .then(|| (random.state(), machine.random.state()));
            let mut tried = Vec::new();
            for _ in 0..count {
                tried.push(index);
                machine.deferred = None;
                let epoch = machine.next_epoch();
                machine.set_current(&current, epoch);
                machine.next.clear();
                machine.next.resize(current.len(), UNASSIGNED);
                machine.reset_assigned();
                machine.set_slot(LEVEL_SLOT, level_id);
                machine.set_slot(NEXT_LEVEL_SLOT, next_level_id);
                self.walking = index as u32;
                // The worker's generator draws the disjuncts the walk tries, as it draws the
                // actions (`TLCGlobals.simulator.getRNG`).
                if self.simulation.is_generated {
                    machine.generate = Some(Generate {
                        random: *random,
                        has_states: false,
                    });
                }
                let walked = machine.reversible(|machine| {
                    actions[index](machine, &mut |machine: &mut Machine<'_>| {
                        if let Some(debugger) = machine.debugger()
                            && let Some(predecessors) = &predecessors
                            && !machine.next().contains(&UNASSIGNED)
                        {
                            debugger.state(&machine.live(), machine.next(), predecessors);
                        }
                        self.visit(machine, &current, epoch, (level_id, next_level_id))
                    })
                });
                if let Some(generate) = machine.generate.take() {
                    *random = generate.random;
                }
                self.flush(machine);
                match walked {
                    Ok(()) => {}
                    Err(Bail(reason @ (VIOLATED | ACTION_VIOLATED))) => {
                        if is_walked {
                            self.walk(generators, tried, None);
                        }
                        let (successor, owner) = std::mem::take(&mut self.violated);
                        path.push(&successor, index as u32);
                        let kind = if reason == VIOLATED {
                            ViolationKind::Invariant(owner)
                        } else {
                            ViolationKind::ActionProperty(owner)
                        };
                        self.stop(machine, &path, kind).map_err(decline_failure)?;
                        return Ok(true);
                    }
                    // `SimulationWorker.addElement` reports a check of a successor that fails
                    // with the trace to the successor, and the worker's `simulateAndReport` any
                    // other error with the trace to the state it was expanding.
                    Err(bail) => {
                        let site = match self.failing.take() {
                            Some((Some(site), successor)) => {
                                path.push(&successor, index as u32);
                                site
                            }
                            Some((None, _)) => return Err(decline_failure(bail)),
                            None => {
                                self.failed_action = Some(index as u32);
                                ErrorSite::Next
                            }
                        };
                        // `SimulationWorker.addElement` throws an incomplete successor with the
                        // trace to it, which TLC prints with the variables it lacks.
                        if bail.0 == INCOMPLETE_SUCCESSOR
                            && site == ErrorSite::Next
                            && machine.output.is_empty()
                            && let Some(successor) = self.incomplete.take()
                        {
                            path.push(&successor, index as u32);
                            self.successor_failure = Some(SuccessorFailure::Incomplete);
                            let kind = ViolationKind::Error { site };
                            self.stop(machine, &path, kind).map_err(decline_failure)?;
                            return Err(Bail(FAILED));
                        }
                        if bail.0 == GENERATED_CASE {
                            self.successor_failure = Some(SuccessorFailure::GeneratedCase);
                            self.stop(machine, &path, ViolationKind::Error { site })
                                .map_err(decline_failure)?;
                            return Err(Bail(FAILED));
                        }
                        if bail.0 == INCOMPLETE_SUCCESSOR
                            || !is_noted_failure(bail.0)
                            || !machine.output.is_empty()
                        {
                            return Err(decline_failure(bail));
                        }
                        let kind = ViolationKind::Error { site };
                        self.stop(machine, &path, kind).map_err(decline_failure)?;
                        return Err(Bail(FAILED));
                    }
                }
                if is_exploring {
                    actions_of_states.resize(self.next_states.len(), index);
                } else if !self.next_states.is_empty() {
                    break;
                }
                index = (index + stride) % count;
            }
            let choice = if let Some(debugger) = machine.debugger() {
                let choice = debugger.generated(&machine.live(), Some(&current), &self.next_states);
                if debugger.is_terminated() {
                    return Ok(true);
                }
                choice
            } else {
                GenerationStep::Continue
            };
            drop(generation);
            let rewound = match choice {
                GenerationStep::Out if path.length == 1 => return Ok(false),
                GenerationStep::Out => Some(path.length - 1),
                // TLC's `gotoState` retains the selected trace state's predecessors.
                GenerationStep::Rewind(level) if (1..=path.length).contains(&level) => Some(level),
                _ => None,
            };
            if let Some(level) = rewound {
                path.length = level;
                path.ids.truncate(level * path.width);
                path.actions.truncate(level - 1);
                machine.simulation.steps.truncate(level - 1);
                random.next_index(1);
                continue;
            }
            if self.next_states.is_empty() {
                if is_walked {
                    self.walk(generators, tried, None);
                }
                if self.check_deadlock {
                    let kind = ViolationKind::Deadlock { atom: None };
                    self.stop(machine, &path, kind).map_err(decline_failure)?;
                    return Ok(true);
                }
                break;
            }
            let chosen = match choice {
                GenerationStep::Select(i) if i < self.next_states.len() => {
                    // ExplorationWorker draws from the singleton installed by setElement.
                    random.next_index(1);
                    i
                }
                _ => random.next_index(self.next_states.len()),
            };
            if is_exploring {
                index = actions_of_states[chosen];
            }
            if is_walked {
                self.walk(generators, tried, Some(chosen));
            }
            if let Some(deferred) = self.deferred[chosen].take() {
                machine.simulation.action = None;
                let locals = std::mem::replace(&mut machine.locals, deferred.locals);
                let epoch = machine.next_epoch();
                machine.set_current(&deferred.current, epoch);
                machine.set_next(&deferred.next);
                let executed = (deferred.evaluate)(machine);
                machine.locals = locals;
                self.flush(machine);
                executed.map_err(decline_failure)?;
            }
            path.push(&self.next_states[chosen], index as u32);
            machine.simulation.steps.push(index as u32);
        }
        if machine.registers.is_exit {
            return Ok(false);
        }
        // `SimulationWorker.simulateRandomTrace` checks the behavior against the temporal
        // properties before it counts its length, at the level its last state has then.
        let level = match self.live {
            Some(_) => match self.check_liveness(machine, &path)? {
                Some(level) => level,
                None => return Ok(true),
            },
            None => path.length,
        };
        let length = i64::from(self.simulation.depth).min(level as i64);
        match self.tally {
            Some((tally, _)) => {
                if self.simulation.traces.is_some() {
                    let length_kept = u32::try_from(length).expect("a trace no longer than -depth");
                    self.lengths_kept.push(length_kept);
                }
                let _ = tally
                    .lengths
                    .try_update(Ordering::Relaxed, Ordering::Relaxed, |lengths| {
                        Some(add_length(
                            lengths,
                            length,
                            tally.traces.load(Ordering::Relaxed),
                        ))
                    });
            }
            None => {
                self.lengths = add_length(self.lengths, length, self.traces);
                machine.simulation.lengths = self.lengths;
            }
        }
        if !is_exploring && let Some(write) = self.trace_writer {
            let kept = self.nonstuttering(machine, &path)?;
            write(FinishedTrace {
                worker: self.tally.map_or(0, |(_, worker)| worker),
                number: self.traces - 1,
                store: &machine.store,
                startup_values: machine.startup_values.as_deref().unwrap_or_default(),
                startup_random: machine.startup_random,
                holds_collapsed: machine.program.holds_collapsed(),
                states: kept
                    .into_iter()
                    .map(|position| {
                        (
                            position.checked_sub(1).map(|step| path.actions[step]),
                            path.state(position),
                        )
                    })
                    .collect(),
            })?;
        }
        Ok(false)
    }

    fn walk(&mut self, generators: Option<(u64, u64)>, tried: Vec<usize>, chosen: Option<usize>) {
        self.walked += 1;
        if self.walked > crate::MAX_COVERAGE_STEPS {
            self.walks = Vec::new();
            return;
        }
        let kept = self.next_states.len();
        if let Some(walk) = self.walks.last_mut() {
            walk.steps.push(WalkStep {
                generators,
                tried,
                kept,
                chosen,
            });
        }
    }

    fn note_failure(
        &mut self,
        machine: &Machine<'_>,
        bail: Bail,
        site: ErrorSite,
        states: Vec<Vec<Id>>,
        labels: Vec<Option<u32>>,
    ) -> Bail {
        if !is_noted_failure(bail.0) || !machine.output.is_empty() {
            return decline_failure(bail);
        }
        self.stopped = Some(Stopped {
            kind: ViolationKind::Error { site },
            states,
            labels,
            registers: machine.registers.clone(),
        });
        Bail(FAILED)
    }

    // A trace a violation stopped, without the steps that stutter, as TLC prints it
    // (`SimulationWorker.getTrace`).
    fn nonstuttering(&self, machine: &mut Machine<'_>, path: &Path) -> Outcome<Vec<usize>> {
        // From the last state back, a state equal to the one before it is dropped. TLC compares
        // the states' values in its order of the variables, up to the first that differs, which
        // fails where TLC can't compare them.
        let mut kept = Vec::new();
        for position in (0..path.length).rev() {
            let is_stuttering = position > 0
                && self.is_equal(machine, path.state(position), path.state(position - 1))?;
            if !is_stuttering {
                kept.push(position);
            }
        }
        kept.reverse();
        Ok(kept)
    }

    fn stop(&mut self, machine: &mut Machine<'_>, path: &Path, kind: ViolationKind) -> Outcome<()> {
        let mut kept = self.nonstuttering(machine, path)?;
        // With -depth -1 TLC prints the last state alone (`Simulator.printBehavior`): where the
        // store prints it as TLC does, that state is all the report takes.
        let last = path.state(*kept.last().expect("the initial state"));
        if self.simulation.depth == i32::MAX
            && !matches!(kind, ViolationKind::Error { .. })
            && !machine.program.holds_collapsed()
            && last
                .iter()
                .all(|&value| is_printable(&machine.store, value))
        {
            kept.drain(..kept.len() - 1);
        }
        self.stopped = Some(Stopped {
            kind,
            states: kept
                .iter()
                .map(|&position| path.state(position).to_vec())
                .collect(),
            labels: kept
                .iter()
                .skip(1)
                .map(|&position| Some(path.actions[position - 1]))
                .collect(),
            registers: machine.registers.clone(),
        });
        Ok(())
    }

    // `LiveCheck1.checkTrace` of the behavior, without the steps that stutter
    // (`SimulationWorker.getTrace`): none where it found a counterexample, which stops the
    // simulation, or else the level of the behavior's last state as the trace leaves it. The
    // checker evaluates the atoms as TLC asks for them, on the machine.
    //
    // `getTrace` drops each state equal to the one before it and gives every state it keeps its
    // position in what remains as its level (`setPredecessor`), so the behavior's last state is
    // as deep as the states kept, unless the last step stutters: a state it drops keeps the
    // level it was generated at.
    fn check_liveness(&mut self, machine: &mut Machine<'_>, path: &Path) -> Outcome<Option<usize>> {
        let context = self.context;
        if context.is_live_printing || context.diameter_atoms.contains(&true) {
            return Err(Bail(
                "unsupported: a simulated behavior's temporal properties whose atoms print or read the diameter",
            ));
        }
        let mut kept = Vec::new();
        for position in 0..path.length {
            if position > 0
                && self.is_equal(machine, path.state(position), path.state(position - 1))?
            {
                continue;
            }
            kept.push(position);
        }
        let level = if kept.last() == Some(&(path.length - 1)) {
            kept.len()
        } else {
            path.length
        };
        let width = path.width;
        let mut states: Vec<Id> = Vec::new();
        let mut indices: std::collections::HashMap<&[Id], u32> = std::collections::HashMap::new();
        let mut trace = Vec::with_capacity(kept.len());
        for &position in &kept {
            let state = path.state(position);
            let next = indices.len() as u32;
            let index = *indices.entry(state).or_insert_with(|| {
                states.extend_from_slice(state);
                next
            });
            trace.push(index);
        }
        let count = indices.len();
        let mut successors: Vec<Vec<u32>> = vec![Vec::new(); count];
        for pair in trace.windows(2) {
            let steps = &mut successors[pair[0] as usize];
            if !steps.contains(&pair[1]) {
                steps.push(pair[1]);
            }
        }
        let mut edge_offsets = vec![0u32];
        let mut edges = Vec::new();
        for steps in &successors {
            edges.extend_from_slice(steps);
            edge_offsets.push(edges.len() as u32);
        }
        let parents = vec![-1; count];
        let fingerprints = vec![0; count];
        let graph = tla_live::Graph {
            parents: &parents,
            edge_offsets: &edge_offsets,
            edges: &edges,
            fingerprints: &fingerprints,
            reals: None,
            diameters: None,
            levels: None,
        };
        let properties = self.live.as_ref().expect("the temporal properties");
        let properties: Vec<&[tla_live::Term]> = properties.iter().map(Vec::as_slice).collect();
        let states = crate::spill::Values::from_ids(width, states);
        let found = {
            let answers = crate::live::LiveAnswers {
                machine: std::cell::RefCell::new(&mut *machine),
                atoms: &context.atoms,
                states: &states,
                width,
                edges: &edges,
            };
            tla_live::check_trace(
                &context.live,
                &properties,
                &tla_live::Source {
                    graph: &graph,
                    answers: &answers,
                },
                &trace,
            )
        };
        if !machine.output.is_empty() {
            return Err(Bail(
                "unsupported: a simulated behavior's temporal properties whose atoms print",
            ));
        }
        let (counterexample, violated) = match found {
            Ok(Some(found)) => found,
            Ok(None) => return Ok(Some(level)),
            Err(_) => {
                return Err(Bail(
                    "unsupported: a simulated behavior's temporal properties the checker declines",
                ));
            }
        };
        let printed = &kept[..counterexample.length];
        let back =
            (!counterexample.is_stuttering).then(|| path.actions[kept[counterexample.length] - 1]);
        self.stopped = Some(Stopped {
            kind: ViolationKind::SimulatedLasso {
                loop_start: counterexample.loop_start,
                back,
                violated,
            },
            states: printed
                .iter()
                .map(|&position| path.state(position).to_vec())
                .collect(),
            labels: printed
                .iter()
                .skip(1)
                .map(|&position| Some(path.actions[position - 1]))
                .collect(),
            registers: machine.registers.clone(),
        });
        Ok(None)
    }

    fn is_equal(&self, machine: &mut Machine<'_>, left: &[Id], right: &[Id]) -> Outcome<bool> {
        for &variable in &self.order {
            let (left, right) = (left[variable], right[variable]);
            // A variable an incomplete successor lacks equals only another that lacks it.
            if left != right
                && (left == UNASSIGNED
                    || right == UNASSIGNED
                    || !machine.store.equals_asked(left, right)?)
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // `SimulationWorker.addElement`: a successor the walk completed, checked against the
    // invariants and the action properties, then kept where it is in the model.
    fn visit(
        &mut self,
        machine: &mut Machine<'_>,
        current: &[Id],
        epoch: u64,
        (level_id, next_level_id): (Id, Id),
    ) -> Outcome<()> {
        let context = self.context;
        if machine.next().contains(&UNASSIGNED) {
            self.incomplete = Some(machine.next().to_vec());
            return Err(Bail(INCOMPLETE_SUCCESSOR));
        }
        self.generated += 1;
        machine.simulation.generated = self.generated;
        if let Some((tally, worker)) = self.tally {
            tally.generated[worker]
                .0
                .store(self.generated, Ordering::Relaxed);
        }
        let successor = machine.next().to_vec();
        let deferred = machine.deferred.take().map(|mut deferred| {
            for (value, assigned) in deferred.current.iter_mut().zip(machine.current()) {
                if *value == UNASSIGNED {
                    *value = *assigned;
                }
            }
            for (value, assigned) in deferred.next.iter_mut().zip(&successor) {
                if *value == UNASSIGNED {
                    *value = *assigned;
                }
            }
            deferred
        });
        let successor_epoch = machine.next_epoch();
        let walking = (self.walking, self.records.actions[self.walking as usize]);
        to_successor(machine, successor_epoch, next_level_id, walking);
        let failing = first_failing_changed(machine, &context.invariants, &successor, current);
        to_current(machine, epoch, level_id);
        match failing {
            Ok(None) => {}
            Ok(Some(failing)) => {
                let owner = context.invariant_owners[failing];
                if let Some(sites) = &context.debug_sites {
                    sites.invariants[owner].violation(machine, false);
                }
                self.violated = (successor, owner);
                return Err(Bail(VIOLATED));
            }
            Err((failing, bail)) => {
                let owner = context.invariant_owners[failing] as u32;
                self.failing = Some((Some(ErrorSite::Invariant(owner)), successor));
                return Err(bail);
            }
        }
        for (position, (action, unchanged)) in context.action_properties.iter().enumerate() {
            let holds = holds(machine, action)
                .and_then(|is_held| Ok(is_held || holds(machine, unchanged)?));
            match holds {
                Ok(true) => {}
                Ok(false) => {
                    if let Some(sites) = &context.debug_sites {
                        sites.action_properties[position].action_violation(machine);
                    }
                    self.violated = (successor, position);
                    return Err(Bail(ACTION_VIOLATED));
                }
                Err(bail) => {
                    let site = ErrorSite::ActionProperty(position as u32);
                    self.failing = Some((Some(site), successor));
                    return Err(bail);
                }
            }
        }
        to_successor(machine, successor_epoch, next_level_id, walking);
        let is_state_in_model =
            holds_all_changed(machine, &context.constraints, &successor, current);
        to_current(machine, epoch, level_id);
        // A constraint that fails to evaluate isn't reported here.
        let is_in_model = is_state_in_model
            .and_then(|is_in| Ok(is_in && holds_all(machine, &context.action_constraints)?));
        let is_in_model = match is_in_model {
            Ok(is_in_model) => is_in_model,
            Err(bail) => {
                self.failing = Some((None, successor));
                return Err(bail);
            }
        };
        if is_in_model {
            if let Some(generate) = machine.generate.as_mut() {
                generate.has_states = true;
            }
            self.next_states.push(successor);
            self.deferred.push(machine.deferred.take().or(deferred));
        }
        Ok(())
    }
}

fn to_successor(
    machine: &mut Machine<'_>,
    epoch: u64,
    level: Id,
    (walking, record): (u32, Option<Id>),
) {
    swap(machine, epoch, level);
    let run = &mut machine.simulation;
    run.steps.push(walking);
    std::mem::swap(&mut run.action, &mut run.expanding_action);
    run.action = record;
}

fn to_current(machine: &mut Machine<'_>, epoch: u64, level: Id) {
    swap(machine, epoch, level);
    let run = &mut machine.simulation;
    run.steps.pop();
    run.action = run.expanding_action.take();
}

fn swap(machine: &mut Machine<'_>, epoch: u64, level: Id) {
    std::mem::swap(&mut machine.cur, &mut machine.next);
    machine.epoch = epoch;
    machine.set_slot(LEVEL_SLOT, level);
}

fn decline_failure(bail: Bail) -> Bail {
    if is_engine_limit(bail.0) {
        return bail;
    }
    Bail("unsupported: a failure evaluating the model in a simulation")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn printed(lengths: i64, traces: u64) -> (i64, i64) {
        let mean = lengths & 0xFFFF_FFFF;
        let squares = (lengths as u64 >> 32) as f64;
        (mean, (squares / (traces as f64 + 1.0)).round() as i64)
    }

    #[test]
    fn merges_one_workers_lengths_as_it_folds_them() {
        let lengths = [3, 9, 4, 4, 12, 1];
        let folded = lengths
            .iter()
            .zip(1..)
            .fold(0, |folded, (&length, traces)| {
                add_length(folded, i64::from(length), traces)
            });
        assert_eq!(merge_lengths(&[lengths.to_vec()]), folded);
    }

    // What TLC printed of three workers' 200 traces of 20 steps each, which a fold in one order
    // would put at their mean of 20.
    #[test]
    fn merges_several_workers_lengths_as_tlc_folds_them() {
        let lengths = vec![vec![20; 200]; 3];
        assert_eq!(printed(merge_lengths(&lengths), 600), (13, 50));
        let lengths = vec![vec![20; 200]; 4];
        assert_eq!(printed(merge_lengths(&lengths), 800), (12, 64));
    }

    fn lower(source: &str, config: &str) -> tla_ir::Ir {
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
                is_warning_enabled: false,
                is_spec_described: false,
                random_seed: 0,
                root_extendees: &[],
            },
            &|_, _, _| Vec::new(),
        )
        .expect("a valid model");
        let ir = tla_ir::decode(&model.ir).expect("an IR that decodes");
        tla_trace::add_actions(&ir).expect("TLC's actions")
    }

    struct Quiet;
    impl Reporter for Quiet {
        fn initial_states_started(&mut self) {}
        fn initial_states_progress(&mut self, _count: u64) {}
        fn initial_states(&mut self, _generated: u64, _distinct: u64) {}
        fn progress(&mut self, _generated: u64, _distinct: u64, _queued: u64, _depth: u64) {}
        fn print(&mut self, _store: &Store, _prints: &Prints) {}
    }

    /// What a simulation counts and prints of its violation, or why it declines.
    fn run(ir: &tla_ir::Ir, workers: usize, traces: u64, releases_always: bool) -> String {
        let settings = Settings {
            workers,
            is_violation_reported: true,
            ..Settings::default()
        };
        let simulation = Simulation {
            traces: Some(traces),
            depth: 30,
            seed: 11,
            aril: 0,
            is_generated: false,
            initial_action: None,
            is_walked: false,
        };
        let outcome = crate::on_nesting_stack(|| {
            TEST_RELEASES_ALWAYS.with(|releases| releases.set(releases_always));
            simulate(ir, &settings, &simulation, &mut Quiet)
        });
        match outcome {
            SimulationOutcome::Simulated(run) => {
                let states = run.violation.map(|violation| {
                    violation
                        .states
                        .iter()
                        .flatten()
                        .map(|&id| tla_values::print::format_value(&violation.store, id).unwrap())
                        .collect::<Vec<_>>()
                });
                format!(
                    "{} {} {} {states:?}",
                    run.generated, run.traces, run.lengths
                )
            }
            SimulationOutcome::Declined(reason) => format!("declined: {reason}"),
            _ => panic!("a simulation that doesn't start"),
        }
    }

    // Letting go of each trace's values as it ends must leave what the later traces do as it is.
    #[test]
    fn simulates_alike_whether_or_not_it_keeps_the_values_of_finished_traces() {
        let source = r#"---- MODULE Released ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Randomization
CONSTANT Nodes
VARIABLES n, log, seen, names, sent
vars == <<n, log, seen, names, sent>>
RECURSIVE Sum(_)
Sum(s) == IF s = <<>> THEN 0 ELSE Head(s) + Sum(Tail(s))
Late == {i * 5003 : i \in 1..40}
Init == n = 1 /\ log = [p \in Nodes |-> <<>>] /\ seen = {} /\ names = "a" /\ sent = {}
Append1(p) ==
    /\ Len(log[p]) < 6
    /\ log' = [log EXCEPT ![p] = Append(@, n * 1009 + Len(@))]
    /\ sent' = sent \cup {[from |-> p, value |-> n * 7919, kind |-> "append"]}
    /\ UNCHANGED <<n, seen, names>>
Count == /\ n' = (n * 31 + 7) % 65521
         /\ seen' = {x \in seen : x > n} \cup {n, <<n>>[1] + 5000}
         /\ UNCHANGED <<log, names, sent>>
Take == \E m \in sent : sent' = sent \ {m} /\ n' = m.value % 65521 /\ UNCHANGED <<log, seen, names>>
Name == names' = ToString(n * 1000) /\ UNCHANGED <<n, log, seen, sent>>
Jump == n % 5 = 0 /\ n' \in Late /\ UNCHANGED <<log, seen, names, sent>>
Next == (\E p \in Nodes : Append1(p)) \/ Count \/ Take \/ Jump
Naming == Next \/ Name
Setting == Next /\ TLCSet(1, Sum(log[CHOOSE p \in Nodes : TRUE]) + n)
Drawing == Next \/ (n' = RandomElement(1..60000) /\ UNCHANGED <<log, seen, names, sent>>)
Shaping == Next \/ (seen' = {[x \in {ToString(n)} |-> n][ToString(n)]} /\ UNCHANGED <<n, log, names, sent>>)
Bounded == \A p \in Nodes : Len(log[p]) < 7 /\ (n > 60000 => Sum(<<n, 1>>) = n + 1)
Rare == ~(n > 60000 /\ Cardinality(sent) = 4 /\ Cardinality(seen) = 3)
===="#;
        for (next, invariant, workers) in [
            ("Next", "Bounded", 1),
            ("Next", "Rare", 1),
            ("Next", "Bounded", 3),
            ("Naming", "Bounded", 1),
            ("Setting", "Bounded", 1),
            ("Drawing", "Bounded", 1),
            ("Shaping", "Bounded", 1),
        ] {
            let config = format!(
                "CONSTANT Nodes = {{p1, p2}}\nINIT Init\nNEXT {next}\nINVARIANT {invariant}\n\
                 CHECK_DEADLOCK FALSE\n"
            );
            let ir = lower(source, &config);
            let kept = run(&ir, workers, 400, false);
            assert!(!kept.starts_with("declined"), "{next}: {kept}");
            assert_eq!(kept.contains("Some"), invariant == "Rare", "{next}: {kept}");
            assert_eq!(
                run(&ir, workers, 400, true),
                kept,
                "{next}, {workers} workers"
            );
        }
    }

    #[test]
    fn lets_go_of_the_values_of_finished_traces() {
        let program_values = |releases_always| {
            let ir = lower(
                "---- MODULE Counted ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in 1..50\n\
                 Next == x' = (x * 7919 + 13) % 20011 \\/ x' = (x * 104729 + 7) % 20011\n====",
                "INIT Init\nNEXT Next\n",
            );
            let counted = std::sync::atomic::AtomicUsize::new(0);
            let writer = |trace: FinishedTrace<'_>| {
                counted.fetch_max(trace.store.value_count(), Ordering::Relaxed);
                Ok(())
            };
            crate::on_nesting_stack(|| {
                TEST_RELEASES_ALWAYS.with(|releases| releases.set(releases_always));
                let simulation = Simulation {
                    traces: Some(500),
                    depth: 30,
                    seed: 3,
                    aril: 0,
                    is_generated: false,
                    initial_action: None,
                    is_walked: false,
                };
                simulate_with_files(
                    &ir,
                    &Settings::default(),
                    &simulation,
                    &mut Quiet,
                    Some(&writer),
                );
            });
            counted.into_inner()
        };
        let (kept, released) = (program_values(false), program_values(true));
        assert!(released * 2 < kept, "{released} of {kept} values");
    }

    // What every trace comes to again keeps its id past the first trace, and so what the memo
    // tables hold of it, though each trace's other values go.
    #[test]
    fn keeps_the_values_that_recur_in_every_trace() {
        let ir = lower(
            "---- MODULE Recurring ----\nEXTENDS Integers, Sequences\nVARIABLES s, x\n\
             Init == s = <<>> /\\ x \\in 1..50\n\
             Next == s' = Append(s, Len(s) + 5000) /\\ \\E i \\in 1..(1 + (x % 9)) : x' = (x * 7919 + i) % 20011\n\
             ====",
            "INIT Init\nNEXT Next\n",
        );
        let kept = std::sync::Mutex::new(std::collections::HashMap::<(usize, usize), Id>::new());
        let writer = |trace: FinishedTrace<'_>| {
            let mut kept = kept.lock().unwrap();
            for (step, (_, state)) in trace.states.iter().enumerate().skip(1) {
                let s = (0..2)
                    .find(|&at| trace.store.kind_of(state[at]) == tla_values::store::KIND_TUPLE)
                    .expect("the sequence");
                let first = *kept.entry((step, s)).or_insert(state[s]);
                assert_eq!(state[s], first, "trace {}, step {step}", trace.number);
            }
            Ok(())
        };
        crate::on_nesting_stack(|| {
            TEST_RELEASES_ALWAYS.with(|releases| releases.set(true));
            let simulation = Simulation {
                traces: Some(200),
                depth: 20,
                seed: 5,
                aril: 0,
                is_generated: false,
                initial_action: None,
                is_walked: false,
            };
            simulate_with_files(
                &ir,
                &Settings::default(),
                &simulation,
                &mut Quiet,
                Some(&writer),
            );
        });
        assert_eq!(kept.into_inner().unwrap().len(), 20);
    }
}
