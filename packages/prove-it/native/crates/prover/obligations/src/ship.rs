use crate::errors::{ObligationError, Result};
use crate::expression::{Sequent, exprify_sequent};
use crate::format::render_doc;
use crate::index::PrintedObligation;
use crate::isabelle::encode::{
    IsabelleProof, encode_isabelle, join_isabelle_theory, write_isabelle_proof,
};
use crate::levels::{AT_ASSERTION, get_level_info};
use crate::prep::action::process_obligation;
use crate::prep::methods::{Method, find_methods};
use crate::prep::normalize::{flatten, normalize_expand};
use crate::printer::{format_obligation, print_sequent};
use crate::ptl::encode::encode_ptl;
use crate::smt::encode::encode_smt;
use crate::smt::rewrite::EncodingSession;
use crate::zenon::encode::encode_zenon;

type Encoder = fn(usize, &Sequent, &Method, &str, &mut EncodingSession) -> Result<String>;

fn ship_first_order(sequent: &Sequent, flatten_obligations: bool) -> Result<Sequent> {
    // Action.process_eob computes levels before its rewrites can erase a malformed application.
    if let Err(error @ ObligationError::Proof { .. }) =
        get_level_info(&None, &exprify_sequent(sequent))
    {
        if error.message() == "Invalid number of arguments" {
            return Err(ObligationError::proof_failure(
                "Invalid number of arguments",
                "Expr.Levels: ARITY",
            ));
        }
        if matches!(&error, ObligationError::Proof { exception, .. } if exception == AT_ASSERTION) {
            return Err(error);
        }
    }
    let sequent = process_obligation(sequent)?;
    if flatten_obligations {
        flatten(&sequent)
    } else {
        Ok(sequent)
    }
}

pub const DEFAULT_SMT_LOGIC: &str = "UFNIA";

/// Prep.pp_print_ob writes a heading and the shipped sequent. Smtlib.pp_print_obligation adds
/// three header lines and a blank line before set-logic, following any resource-limit option.
pub fn smt_logic_line(
    normalized: &Sequent,
    has_rlimit: bool,
    flatten_obligations: bool,
) -> Result<usize> {
    let sequent = ship_first_order(normalized, flatten_obligations)?;
    let printed = render_doc(&print_sequent(&sequent)?, 68)?;
    Ok(1 + printed.lines().count() + usize::from(has_rlimit) + 4 + 1)
}

/// Whether `prover` receives Smtlib.pp_print_obligation's text, as the methods of Prep's
/// gen_smt_solve that Prove It encodes for do: the default solver, Z3, CVC4 (the method `cvc3`),
/// Yices and veriT. Each of their encodings runs Encode.Standardize, which numbers the CASE
/// errors of a run.
pub fn is_smt_lib(prover: &str) -> bool {
    matches!(prover, "smt" | "z3" | "cvc3" | "yices" | "verit")
}

fn encode_smt_problem(
    _id: usize,
    sequent: &Sequent,
    method: &Method,
    logic: &str,
    session: &mut EncodingSession,
) -> Result<String> {
    let budget = match method.rlimit {
        None => String::new(),
        Some(rlimit) => format!("(set-option :rlimit {rlimit})\n"),
    };
    Ok(budget + &encode_smt(sequent, logic, session)?)
}

// Prep's cvc3_solve and yices_solve: the text the default solver receives, without a budget, which
// only Z3 reads.
fn encode_solver_problem(
    _id: usize,
    sequent: &Sequent,
    _method: &Method,
    logic: &str,
    session: &mut EncodingSession,
) -> Result<String> {
    encode_smt(sequent, logic, session)
}

// Prep.verit_solve: Smtlib.pp_print_obligation sets veriT's logic to UFLIA.
fn encode_verit_problem(
    _id: usize,
    sequent: &Sequent,
    _method: &Method,
    _logic: &str,
    session: &mut EncodingSession,
) -> Result<String> {
    encode_smt(sequent, "UFLIA", session)
}

fn encode_zenon_problem(
    id: usize,
    sequent: &Sequent,
    _method: &Method,
    _logic: &str,
    _session: &mut EncodingSession,
) -> Result<String> {
    encode_zenon(id, sequent)
}

fn encode_isabelle_problem(
    id: usize,
    sequent: &Sequent,
    method: &Method,
    _logic: &str,
    _session: &mut EncodingSession,
) -> Result<String> {
    encode_isabelle(id, sequent, method.tactic.as_deref().unwrap_or("auto"))
}

// Prep.spass_solve: Prep.pp_print_ob's comment, the obligation as Proof.Fmt prints it with each
// line marked `%%\t`, and then Smtlib.pp_print_obligation's script for the solver `fof`. That is
// SMT-LIB, whose first line is a `;;` comment, which SPASS's TPTP parser rejects; what follows
// the comment changes nothing SPASS answers, so this writes the SMT encoder's script there, which
// fails where `fof`'s would.
fn encode_spass_problem(
    id: usize,
    sequent: &Sequent,
    _method: &Method,
    logic: &str,
    session: &mut EncodingSession,
) -> Result<String> {
    let start = session.case_errors;
    let script = encode_smt(sequent, logic, session)?;
    if session.case_errors != start {
        return Err(ObligationError::unsupported(
            "an incomplete CASE, which the encoding for SPASS numbers",
        ));
    }
    let printed = format_obligation(sequent, false)?;
    let mut text = String::from("%% Proof obligation:\n");
    for line in printed.split('\n') {
        text.push_str("%%\t");
        text.push_str(line);
        text.push('\n');
    }
    text.push_str(&format!(";; Proof obligation #{id}\n\n{script}"));
    Ok(text)
}

fn encode_ls4_problem(
    _id: usize,
    sequent: &Sequent,
    _method: &Method,
    _logic: &str,
    _session: &mut EncodingSession,
) -> Result<String> {
    encode_ptl(sequent)
}

fn get_encoder(prover: &str) -> Result<Encoder> {
    match prover {
        "smt" | "z3" => Ok(encode_smt_problem),
        "cvc3" | "yices" => Ok(encode_solver_problem),
        "verit" => Ok(encode_verit_problem),
        "zenon" => Ok(encode_zenon_problem),
        "isabelle" => Ok(encode_isabelle_problem),
        "ls4" => Ok(encode_ls4_problem),
        "spass" => Ok(encode_spass_problem),
        _ => Err(ObligationError::unsupported(format!(
            "the {prover} backend"
        ))),
    }
}

/// The text `prover` receives for an obligation that Prep.normalize_expand has already
/// normalized, so a driver normalizes once for every backend and fingerprint.
pub fn encode_normalized(
    prover: &str,
    id: usize,
    normalized: &Sequent,
    method: &Method,
    logic: &str,
    session: &mut EncodingSession,
    flatten_obligations: bool,
) -> Result<String> {
    let encoder = get_encoder(prover)?;
    if prover == "ls4" {
        encoder(id, normalized, method, logic, session)
    } else {
        encoder(
            id,
            &ship_first_order(normalized, flatten_obligations)?,
            method,
            logic,
            session,
        )
    }
}

/// The text one backend receives for an obligation, for comparing with tlapm's. The SMT encoder
/// counts in `session` the CASE errors it standardizes, so a run passes each obligation the count
/// the earlier ones leave.
pub fn encode_for_backend(
    obligation: &PrintedObligation,
    prover: &str,
    session: &mut EncodingSession,
) -> Result<String> {
    get_encoder(prover)?;
    let methods = find_methods(&obligation.sequent, obligation.method.as_ref())?;
    let method = methods
        .provers
        .iter()
        .find(|candidate| candidate.prover == prover)
        .cloned()
        .unwrap_or_else(|| Method {
            prover: prover.to_owned(),
            time_limit_ms: f64::INFINITY,
            rlimit: None,
            tactic: None,
        });
    let sequent = normalize_expand(
        &obligation.sequent,
        obligation.method.as_ref(),
        Some(&methods),
        obligation.is_enabled_axioms_sound,
        None,
        &mut |_| {},
    )?;
    encode_normalized(
        prover,
        obligation.id,
        &sequent,
        &method,
        DEFAULT_SMT_LOGIC,
        session,
        true,
    )
}

#[derive(Clone, Debug)]
pub struct ProofAttempt {
    pub method: Method,
    pub is_proved: bool,
    pub is_reused: bool,
}

pub fn encode_proof_theory(
    name: &str,
    attempts: &[Vec<ProofAttempt>],
    obligations: &[PrintedObligation],
    flatten_obligations: bool,
) -> Result<String> {
    let mut proofs = Vec::new();
    for (index, report) in attempts.iter().enumerate() {
        for attempt in report {
            if attempt.method.prover != "isabelle" || !attempt.is_proved || attempt.is_reused {
                continue;
            }
            let obligation = obligations
                .get(index)
                .ok_or_else(ObligationError::assert_failure)?;
            proofs.push(write_isabelle_proof(&IsabelleProof {
                id: obligation.id,
                sequent: ship_first_order(
                    &normalize_expand(
                        &obligation.sequent,
                        obligation.method.as_ref(),
                        None,
                        obligation.is_enabled_axioms_sound,
                        None,
                        &mut |_| {},
                    )?,
                    flatten_obligations,
                )?,
                tactic: attempt.method.tactic.clone().unwrap_or("auto".to_owned()),
            }));
        }
    }
    join_isabelle_theory(name, proofs)
}
