//! The evaluator recurses with the expressions and values it evaluates, so a caller runs it on a
//! thread with a deep stack, as the search runs.

mod action;
mod alias;
mod coverage;
mod deflate;
mod dump;
mod eval;
mod failure;
mod fingerprint;
mod postcondition;
mod pretty;
mod print;
mod random;
mod rebuild;
mod repl;
mod sets;
mod split;
mod value;
mod view;

pub use alias::{Alias, Aliases};
pub use coverage::{
    CoverageMessage, CoverageReport, DfidEnd, DfidExpansion, Walk, WalkStep, decline_coverage,
};
pub use dump::TraceDump;

/// The texts TLC interns as it computes the model's constant definitions, `definitions` by index
/// in TLC's order, past the first `interned` texts the IR ranks, in the order it interns them.
pub fn get_startup_texts(
    ir: &tla_ir::Ir,
    definitions: &[tla_ir::Index],
    interned: usize,
) -> Vec<Box<[u16]>> {
    eval::Evaluator::get_startup_texts(ir, definitions, interned)
}
pub use eval::{
    Registers, debug_exception, is_jvm_charset, substitute_overflows, take_endless_recursion,
    terse_text,
};
pub use failure::{
    Assumption, Failure, FailureState, FingerprintFailure, Incomplete, Replay,
    SIMULATED_ACTION_PROPERTY_FAILED, SIMULATED_INVARIANT_FAILED, SimulatedFailure, Site,
    StartupUntil, format_call_stack,
};
pub use postcondition::{Checked, CounterExample, PostconditionInputs, Stats, Verdict};
pub use pretty::pretty_print;
pub use print::{format_print, format_printed, format_units, format_value};
pub use rebuild::Rebuilder;
pub use repl::{Held, Replied, Reply};
pub use split::{Described, SPLIT_BOUND_EFFECTS, SpecDescription, add_actions, add_spec};
pub use value::RECORD_VALUE_FIELDS;
pub use value::{Class, LazySet, Set, SetClass, Text, Value, from_store, java_set_class};

/// Where the evaluator can't follow TLC yet: the caller reports `not native yet: <reason>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unsupported(pub String);

/// What the last state of a trace is to TLC, which decides how TLC finds it and which states it
/// rebuilds (`known` in `toTrace`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ending {
    /// A state the search kept, as a deadlock's: TLC recovers every state.
    Kept,
    /// A state that violates an invariant or an action property, which TLC holds as it found it:
    /// matched by its value, and printed with the one before it as TLC has them.
    Violation,
    /// A successor whose checks failed to evaluate, as an action constraint's, which TLC holds as
    /// it holds a violating one, having checked it up to the check that failed.
    Failed,
    /// A lasso's last state: TLC recovers every state, and doesn't rebuild the trace again.
    Lasso,
    /// A finite temporal counterexample. TLC evaluates the ALIAS as it recovers each successor.
    Accepted,
}

/// A Print or warning produced by evaluating the actual source expression, in evaluation order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OutputEvent<T = Vec<String>> {
    Print(T),
    Warning(tla_ir::RuntimeWarning),
}

/// The states of a trace as TLC prints them, with what the spec printed as TLC rebuilt them. Each
/// print is the text of each value Print or PrintT printed, which the caller pretty prints and
/// joins as it does a print during the search.
pub struct Trace {
    pub states: Vec<TraceState>,
    /// What TLC prints after the trace, as it rebuilds a violation's trace once more
    /// (`traceOutput`); for a trace of one state, what the initial predicate printed.
    pub trace_output: Vec<crate::OutputEvent>,
    /// The final state is the held successor that TLC failed to recover by replay.
    pub is_successor_lost: bool,
    /// States enumerated through the first match for a one-state trace, when in TLC order, where
    /// `Rebuilder::count_initial_states` asks for it.
    pub initial_count: Option<u64>,
    pub(crate) quiet_prefixes: Option<Vec<bool>>,
}

impl Trace {
    pub fn new(
        states: Vec<TraceState>,
        trace_output: Vec<OutputEvent>,
        is_successor_lost: bool,
    ) -> Self {
        Self {
            states,
            trace_output,
            is_successor_lost,
            initial_count: None,
            quiet_prefixes: None,
        }
    }
}

pub struct TraceState {
    /// Each variable's value, in the IR's order of the variables, as TLC holds it when it prints
    /// the state: sorted where TLC fingerprinted the state.
    pub values: Vec<Value>,
    /// The position in the model's actions of the action that took the step to this state, as
    /// `Tool.getState` finds it: the first whose walk reaches a state TLC takes for this one.
    /// `None` for the first state, a stuttering step, or a model whose IR carries no actions.
    pub action: Option<u32>,
    /// What TLC prints before the state.
    pub printed: Vec<crate::OutputEvent>,
}
