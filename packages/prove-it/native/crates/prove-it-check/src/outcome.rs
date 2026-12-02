use tla_front::errors::SanyReport;

use crate::plain::Variable;

#[derive(Clone, Default)]
pub struct Outcome {
    /// The status, where the check ends as the library reports it: none where TLC stops before it
    /// searches, such as at a spec SANY rejects, for which the library throws.
    pub status: Option<&'static str>,
    /// The counts of TLC's statistics, which are zero where TLC prints none, as at a violation by an
    /// initial state.
    pub counts: Counts,
    /// What the spec printed as TLC computed its constants, checked its assumptions and searched,
    /// as it rebuilt and printed a violation's trace and checked the postconditions on it, and as
    /// it checked the postconditions after a search that completed, each print as a line, in the
    /// order TLC prints them.
    pub prints: Vec<String>,
    /// SANY's warnings, which the library's check prints before the prints where its caller
    /// didn't print SANY's report.
    pub sany_warnings: Vec<String>,
    pub violations: Vec<Reported>,
    /// Where TLC stops before it searches, the error the library throws, as the TypeScript check
    /// throws it.
    pub thrown: Option<Thrown>,
    /// Each library event with the number of spec prints that precede it.
    pub progress: Vec<(usize, Progress)>,
}

/// `TlaSyntaxError` for the errors SANY reports, `TlaConfigError`, `TlaEvaluationError`, or
/// `TlaStackOverflowError` for TLC's StackOverflowError; or why the library declines, where it
/// doesn't know all TLC prints before the error.
#[derive(Clone)]
pub enum Thrown {
    Syntax(SanyReport),
    Config(String),
    Evaluation(String),
    StackOverflow,
    NotNative(&'static str),
}

#[derive(Clone)]
pub enum Progress {
    Parsed,
    Startup(tla_front::model::StartupProgress),
    InitialStatesStarted,
    InitialStatesCount(u64),
    InitialStatesComputed {
        generated: u64,
        distinct: u64,
    },
    Search(Counts),
    LivenessStarted {
        branches: u64,
        states: u64,
        current_counts: Option<Counts>,
    },
    LivenessFinished,
    Warning {
        code: u32,
        text: String,
    },
    Violation {
        status: &'static str,
        index: usize,
    },
}

#[derive(Clone, Copy, Default)]
pub struct Counts {
    pub generated: u64,
    pub distinct: u64,
    pub queued: u64,
    pub depth: u64,
}

/// A violation or an error TLC reports: its message's code and text, and the behavior it prints
/// with it. A lasso's cycle starts at `loop_start`, which is the last state where it stutters.
#[derive(Clone)]
pub struct Reported {
    pub code: u32,
    pub headline: String,
    pub states: Vec<ReportedState>,
    pub loop_start: Option<usize>,
}

/// A state of a behavior: TLC's label of the step to it, and its variables in TLC's order, or the
/// fields of the ALIAS TLC prints in their place.
#[derive(Clone)]
pub struct ReportedState {
    pub label: String,
    pub variables: Vec<Variable>,
}
