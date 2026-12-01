//! tlapm's SMT solvers that Prove It has no port of: CVC4 (the method `cvc3`), Yices and veriT.
//! Each decision runs the solver installed on the machine as Prep.gen_smt_solve does: the text in
//! a temporary file with the suffix tlapm gives it, the command line of Params, the solver's
//! output in a file, and the verdict read from that output. A solver that isn't installed
//! declines, as does WebAssembly, which runs no program.

use prove_decide::{DecideError, Decision, Limits};

#[cfg(not(target_arch = "wasm32"))]
mod run;

#[cfg(not(target_arch = "wasm32"))]
pub use run::run as run_program;

/// A solver as Params makes it (`make_exec`) and Prep runs it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Solver {
    /// The program `Params.get_exec` looks for.
    pub program: &'static str,
    /// What the command line holds before the file.
    pub arguments: &'static [&'static str],
    /// The suffix of the file Prep's `mk_temps` writes the text to.
    pub suffix: &'static str,
}

/// The solver tlapm runs for `prover`, a name of `Prep`'s `compute_meth`: `Params.cvc4`,
/// `Params.yices` and `Params.verit`, with the suffixes of `cvc3_solve`, `yices_solve` and
/// `verit_solve`.
pub fn get_solver(prover: &str) -> Option<Solver> {
    match prover {
        "cvc3" => Some(Solver {
            program: "cvc4",
            arguments: &["--lang=smt2"],
            suffix: ".smt",
        }),
        "yices" => Some(Solver {
            program: "yices",
            arguments: &["-tc"],
            suffix: ".ys",
        }),
        "verit" => Some(Solver {
            program: "veriT",
            arguments: &[
                "--input=smtlib2",
                "--disable-ackermann",
                "--disable-banner",
                "--disable-print-success",
            ],
            suffix: ".smt2",
        }),
        _ => None,
    }
}

/// Decides `text` with the installed solver `prover` names. Beside the verdict the decision holds
/// what the solver wrote, as tlapm prints it: `output` (its stdout, which a failure's message
/// quotes), `errors` (its stderr, which tlapm copies to its own stdout) and `stop` (`answered`,
/// or why Prove It killed it: `time limit` or `canceled`).
pub fn decide(prover: &str, text: &str, limits: &Limits) -> Result<Decision, DecideError> {
    let Some(solver) = get_solver(prover) else {
        return Err(DecideError::Declined(format!("the {prover} backend")));
    };
    decide_with(solver, text, limits)
}

#[cfg(not(target_arch = "wasm32"))]
fn decide_with(solver: Solver, text: &str, limits: &Limits) -> Result<Decision, DecideError> {
    // tlapm fails the method with an error that holds its PATH, which Prove It can't word.
    let Some(program) = run::find_program(solver.program) else {
        return Err(DecideError::Declined(format!(
            "{}, which isn't installed",
            solver.program
        )));
    };
    run::run(&program, solver.arguments, solver.suffix, text, limits)
}

#[cfg(target_arch = "wasm32")]
fn decide_with(solver: Solver, _text: &str, _limits: &Limits) -> Result<Decision, DecideError> {
    Err(DecideError::Declined(format!(
        "{}, which WebAssembly can't run",
        solver.program
    )))
}

/// Whether the solver `prover` names is installed: `Params.get_exec`'s probe.
#[cfg(not(target_arch = "wasm32"))]
pub fn is_installed(prover: &str) -> bool {
    get_solver(prover).is_some_and(|solver| run::find_program(solver.program).is_some())
}

#[cfg(target_arch = "wasm32")]
pub fn is_installed(_prover: &str) -> bool {
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_solver_has_tlapms_command_line() {
        let cvc4 = get_solver("cvc3").expect("a solver");
        assert_eq!(
            (cvc4.program, cvc4.arguments, cvc4.suffix),
            ("cvc4", &["--lang=smt2"][..], ".smt")
        );
        let yices = get_solver("yices").expect("a solver");
        assert_eq!(
            (yices.program, yices.arguments, yices.suffix),
            ("yices", &["-tc"][..], ".ys")
        );
        let verit = get_solver("verit").expect("a solver");
        assert_eq!(
            (verit.program, verit.arguments, verit.suffix),
            (
                "veriT",
                &[
                    "--input=smtlib2",
                    "--disable-ackermann",
                    "--disable-banner",
                    "--disable-print-success"
                ][..],
                ".smt2"
            )
        );
    }

    #[test]
    fn a_prover_that_is_no_solver_declines() {
        let limits = Limits::new(f64::INFINITY, None, None);
        assert_eq!(
            decide("spass", "", &limits),
            Err(DecideError::Declined("the spass backend".into()))
        );
    }
}
