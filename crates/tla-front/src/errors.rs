pub use tla_syntax::errors::{
    SanyError, SanyReport, SyntaxError, SyntaxFailure, describe_range, format_range,
};

/// `EC.TLC_LIVE_FORMULA_TAUTOLOGY`, which TLC raises for a property's \A over the empty set
/// (`SpecProcessor.processConfigProps`) and for a formula without a solution
/// (`ModelChecker.modelCheckImpl`).
pub const TAUTOLOGY: &str = "Temporal formula is a tautology (its negation is unsatisfiable).";

/// How TLC begins its report of an exception it didn't expect, before the exception's class.
pub const UNEXPECTED_HEAD: &str = "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a ";

/// How TLC begins its report of a RuntimeException it didn't expect (`UNEXPECTED_EXCEPTION`).
pub const UNEXPECTED_EXCEPTION: &str = "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a java.lang.RuntimeException\n: ";

/// How TLC begins its report of an EvalException it didn't expect (`UNEXPECTED_EVAL_EXCEPTION`).
pub const UNEXPECTED_EVAL_EXCEPTION: &str = "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a tlc2.tool.EvalException\n: ";

/// What stops the front end: an error of `errors.ts` it raises as TypeScript does, or a construct
/// it doesn't cover yet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FrontError {
    Syntax(SyntaxError),
    Evaluation(String),
    Config(String),
    /// `TlaStackOverflowError`: TLC overflows its stack, as it does expanding a formula whose
    /// substitutions lead back to it.
    StackOverflow,
    /// What the Rust front end doesn't cover yet.
    NotYet(String),
    /// An error TLC reports after the warnings it prints first, as it starts the liveness
    /// checker.
    Warned(Vec<crate::model::StartupMessage>, Box<FrontError>),
    Printed(Vec<String>, Box<FrontError>),
}

impl From<SyntaxError> for FrontError {
    fn from(error: SyntaxError) -> FrontError {
        FrontError::Syntax(error)
    }
}
