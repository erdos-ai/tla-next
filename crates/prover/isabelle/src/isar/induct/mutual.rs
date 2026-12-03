use super::super::conjunction;
use crate::error::{Res, error_exn};
use crate::pure::drule::zero_var_indexes;
use crate::pure::logic::{list_implies, strip_imp_concl};
use crate::pure::seq::{Seq, empty_seq, single_seq};
use crate::pure::tactic::resolve_tac;
use crate::pure::tactical::{Tactic, primitive, then_tac};
use crate::pure::term::{Name, Term, aconv, mk_free, mk_var, prop_t};
use crate::pure::thm::{
    Instantiation, Thm, assume, concl_of, generalize, generalize_types_and_terms, implies_elim,
    implies_intr, instantiate, instantiate_envir, permute_prems, prem_of, prems_of,
};
use crate::pure::variable::{FixedVars, used_names};
use crate::tla::classical_setup::get_fact;
use crate::tla::logic::load_logic;
use std::rc::Rc;

fn join(thms: &[Thm]) -> Res<Thm> {
    if let [thm] = thms {
        return Ok(thm.clone());
    }
    let mid = thms.len() / 2;
    let left = join(&thms[..mid])?;
    let right = join(&thms[mid..])?;
    let insts = [("A", &left), ("B", &right)].map(|(name, th)| Instantiation {
        variable: mk_var(name, 0, prop_t()),
        term: th.prop.clone(),
    });
    let intro = instantiate(&insts, &get_fact(&load_logic(), "Pure.conjunctionI")?)?;
    implies_elim(&implies_elim(&intro, &left)?, &right)
}

pub(super) fn rule(rules: &[Thm]) -> Res<Thm> {
    let n = rules[0].consumes;
    let mut all = Vec::new();
    for rule in rules {
        all.push(&rule.prop);
        all.extend(rule.tpairs.iter().flat_map(|(x, y)| [x, y]));
        all.extend(rule.hyps.iter());
    }
    let props = all.iter().map(|t| (*t).clone()).collect::<Vec<_>>();
    let fixed = FixedVars::new(&props, used_names(&all))?;
    let mut common: Option<Vec<Term>> = None;
    let mut conclusions = Vec::new();
    for rule in rules {
        let mut thm = permute_prems(0, n as i32, &instantiate_envir(&fixed.env, rule)?)?;
        let prems = prems_of(&thm);
        let Some(prems) = prems.len().checked_sub(n).map(|len| &prems[..len]) else {
            return Err(error_exn("Failed to join given rules into one mutual rule"));
        };
        if let Some(common) = &common {
            if common.len() != prems.len() || !common.iter().zip(prems).all(|(a, b)| aconv(a, b)) {
                return Err(error_exn("Failed to join given rules into one mutual rule"));
            }
        } else {
            common = Some(prems.to_vec());
        }
        for prem in prems {
            thm = implies_elim(&thm, &assume(prem.clone())?)?;
        }
        conclusions.push(thm);
    }
    let mut result = join(&conclusions)?;
    for prem in common.into_iter().flatten().rev() {
        result = implies_intr(&prem, &result)?;
    }
    zero_var_indexes(&generalize_types_and_terms(
        &fixed.types,
        &fixed.terms,
        result.maxidx + 1,
        &result,
    )?)
}

pub(super) fn conclusions(term: &Term) -> Vec<Term> {
    if let Some((left, right)) = conjunction::parts(term) {
        let mut result = conclusions(left);
        result.extend(conclusions(right));
        result
    } else {
        vec![strip_imp_concl(term).clone()]
    }
}

fn uncurry(state: Thm) -> Res<Thm> {
    let goals = prems_of(&state);
    if goals.len() == 1 {
        return Ok(state);
    }
    let names: Vec<Name> = (0..=goals.len()).map(|i| format!("g{i}").into()).collect();
    let (result, names_of_prems) = names.split_last().expect("one conclusion");
    let props: Vec<_> = names_of_prems
        .iter()
        .map(|n| mk_free(n.clone(), prop_t()))
        .collect();
    let source = list_implies(&props, mk_free(result.clone(), prop_t()));
    let combined = conjunction::balanced(&props);
    let hypotheses = conjunction::results(assume(combined.clone())?, &[(None, props.len())])?;
    let mut thm = assume(source.clone())?;
    for hyp in hypotheses {
        thm = implies_elim(&thm, &hyp)?;
    }
    thm = generalize(
        &names,
        0,
        &implies_intr(&source, &implies_intr(&combined, &thm)?)?,
    )?;
    let instances = names
        .into_iter()
        .zip(goals.into_iter().chain([concl_of(&state).clone()]))
        .map(|(n, t)| Instantiation {
            variable: mk_var(n, 0, prop_t()),
            term: t,
        })
        .collect::<Vec<_>>();
    implies_elim(&instantiate(&instances, &thm)?, &state)
}

fn split(index: i32, n: usize, state: Thm) -> Res<Seq<Thm>> {
    if n == 1 {
        return Ok(single_seq(state));
    }
    if conjunction::parts(&prem_of(&state, index)?).is_none() {
        return Ok(empty_seq());
    }
    let intro = get_fact(&load_logic(), "Pure.conjunctionI")?;
    let mid = n / 2;
    then_tac(
        resolve_tac(&[intro])(index),
        then_tac(
            Rc::new(move |s| split(index + 1, n - mid, s)),
            Rc::new(move |s| split(index, mid, s)),
        ),
    )(state)
}

pub(super) fn prepare(tactics: Vec<Tactic>) -> Tactic {
    crate::pure::goal::select_goal(Rc::new(move |state| {
        let mut steps: Vec<Tactic> = vec![Rc::new({
            let n = tactics.len();
            move |state| split(1, n, state)
        })];
        for (i, tactic) in tactics.iter().enumerate().rev() {
            let tactic = tactic.clone();
            steps.push(crate::pure::goal::select_goal(Rc::new(move |state| {
                let n = conclusions(&prem_of(&state, 1)?).len();
                if n == 1 {
                    return tactic(state);
                }
                let mut inner: Vec<Tactic> = vec![Rc::new(move |state| split(1, n, state))];
                for j in (1..=n as i32).rev() {
                    inner.push(crate::pure::goal::select_goal(tactic.clone())(j));
                }
                inner.push(primitive(uncurry));
                crate::pure::tactical::every(inner)(state)
            }))(i as i32 + 1));
        }
        if tactics.len() > 1 {
            steps.push(primitive(uncurry));
        }
        crate::pure::tactical::every(steps)(state)
    }))(1)
}
