use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SmtError {
    /// `SmtCanceledError`: the limits stopped the work in the middle of a rewrite or a search.
    Canceled,
    /// `SmtUnsupportedError`: input outside the subset tlapm emits.
    Unsupported(String),
    UnsoundTactic(&'static str),
    Invariant(String),
    Parse(String),
    /// `NlsatUnsupportedError`: what nlsat does not implement, which nra_solver answers unknown on.
    NlsatUnsupported(String),
    /// `PddMemoryOutError`: the pdd manager ran out of nodes; Grobner gives up on the round.
    PddMemoryOut,
}

impl fmt::Display for SmtError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SmtError::Canceled => formatter.write_str("the SMT solver was canceled"),
            SmtError::UnsoundTactic(message) => formatter.write_str(message),
            SmtError::NlsatUnsupported(reason) => {
                write!(formatter, "nlsat does not implement {reason}")
            }
            SmtError::PddMemoryOut => formatter.write_str("the pdd manager ran out of nodes"),
            SmtError::Unsupported(message)
            | SmtError::Invariant(message)
            | SmtError::Parse(message) => formatter.write_str(message),
        }
    }
}

impl std::error::Error for SmtError {}
