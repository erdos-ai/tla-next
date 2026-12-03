//! Transitivity rules from Isabelle/TLA+ and the projection check from Pure/Isar/calculation.ML.

use std::cell::OnceCell;
use std::rc::Rc;

use super::attributes::apply_attributes;
use super::theory::tokenize;
use crate::error::{Res, error_exn};
use crate::pure::drule::multi_resolves;
use crate::pure::envir::{beta_norm, eta_contract};
use crate::pure::logic::strip_assums_concl;
use crate::pure::term::{Term, aconv};
use crate::pure::thm::Thm;
use crate::tla::classical_setup::get_fact;
use crate::tla::context::load_proof_context;
use crate::tla::logic::load_logic;

const TRANS: &[&str] = &[
    "IntegerDivision.dvd_trans",
    "IntegerArithmetic.int_less_leq_trans",
    "IntegerArithmetic.int_leq_less_trans",
    "IntegerArithmetic.int_less_trans",
    "IntegerArithmetic.int_leq_trans",
    "IntegerArithmetic.leq_neq_trans_sym",
    "IntegerArithmetic.leq_neq_trans",
    "IntegerArithmetic.neq_leq_trans_sym",
    "IntegerArithmetic.neq_leq_trans",
    "IntegerArithmetic.less_eq_trans",
    "IntegerArithmetic.eq_less_trans",
    "IntegerArithmetic.leq_eq_trans",
    "IntegerArithmetic.eq_leq_trans",
    "SetTheory.subsetTrans",
    "SetTheory.rev_subsetD",
    "SetTheory.subsetD",
    "SetTheory.subst_set_rev",
    "SetTheory.subst_set",
    "SetTheory.subst_elem_rev",
    "SetTheory.subst_elem",
    "PredicateLogic.iff_trans",
    "PredicateLogic.trans",
    "Pure.transitive",
];

fn conclusion(thm: &Thm) -> Res<Term> {
    Ok(eta_contract(&beta_norm(strip_assums_concl(&thm.prop))?))
}

fn trans_rules() -> Res<Rc<[Thm]>> {
    thread_local! { static TRANS_RULES: OnceCell<Rc<[Thm]>> = const { OnceCell::new() }; }
    if let Some(rules) = TRANS_RULES.with(|cache| cache.get().cloned()) {
        return Ok(rules);
    }
    let logic = load_logic();
    let context = load_proof_context()?;
    let simplified = tokenize("simplified")?;
    let mut rules = Vec::new();
    for &name in TRANS {
        let rule = get_fact(&logic, name)?;
        if matches!(
            name,
            "IntegerArithmetic.leq_neq_trans_sym"
                | "IntegerArithmetic.leq_neq_trans"
                | "IntegerArithmetic.neq_leq_trans_sym"
                | "IntegerArithmetic.neq_leq_trans"
        ) {
            rules.extend(apply_attributes(&context, vec![rule.clone()], &simplified)?);
        }
        rules.push(rule);
    }
    let rules = Rc::from(rules.into_boxed_slice());
    TRANS_RULES.with(|cache| cache.set(Rc::clone(&rules)).ok());
    Ok(rules)
}

pub(super) fn combine(facts: &[Thm], supplied: Option<Vec<Thm>>) -> Res<Vec<Thm>> {
    let rules = match supplied {
        Some(rules) => Rc::from(rules.into_boxed_slice()),
        None => trans_rules()?,
    };
    let inputs = facts.iter().map(conclusion).collect::<Res<Vec<_>>>()?;
    let mut results = multi_resolves(facts, &rules);
    while let Some((result, rest)) = results.pull()? {
        let prop = conclusion(&result)?;
        if !inputs.iter().any(|input| aconv(input, &prop)) {
            return Ok(vec![result]);
        }
        results = rest;
    }
    Err(error_exn("No matching trans rules for calculation"))
}
