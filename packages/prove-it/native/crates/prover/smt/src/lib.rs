pub mod core;
pub mod lp;
pub mod nlsat;
pub mod util;

use prove_decide::{DecideError, Decision, Limits};

use crate::util::error::SmtError;

/// Z3 rejects malformed input with an error, and tlapm counts that as a failure, so a parse error
/// is `DecideError::Prover` with its message.
pub fn decide(text: &str, limits: &Limits) -> Result<Decision, DecideError> {
    core::solver::decide_smt(text, limits).map_err(|error| match error {
        SmtError::Parse(message) => DecideError::Prover(message),
        error => DecideError::Declined(error.to_string()),
    })
}
