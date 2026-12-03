use super::{ProofContext, goal_conv, read_term, rewrite};
use crate::error::{Res, error_exn};
use crate::pure::conv::params_conv_n;
use crate::pure::drule::{asm_rl, comp_incr, norm_hhf_eq};
use crate::pure::logic::{dest_implies, is_implies, mk_implies, occs, strip_assums_concl};
use crate::pure::tactic::{compose_tac, resolve_tac};
use crate::pure::tactical::{Tactic, all_tac, every, subgoal, then_tac};
use crate::pure::term::{
    Name, Term, TermNode, Typ, abstract_over, fastype_of, head_of, incr_boundvars, mk_abs, mk_app,
    mk_free, mk_var, prop_t,
};
use crate::pure::thm::{
    Instantiation, Thm, adjust_maxidx, instantiate, instantiate_types, lift_rule, symmetric,
};
use crate::pure::types::{empty_ty_env, match_types};
use crate::tla::classical_setup::get_fact;
use crate::tla::logic::load_logic;

fn prefix(goal: &Term, count: usize, params: &mut Vec<(Name, Typ)>) -> Res<(Term, Term)> {
    if let Some((quantifier, abstraction)) = goal.dest_app()
        && quantifier.is_const_named("Pure.all")
        && let TermNode::Abs { name, ty, body, .. } = &**abstraction
    {
        params.push((name.clone(), ty.clone()));
        let (prefix, tail) = prefix(body, count, params)?;
        return Ok((
            mk_app(quantifier.clone(), mk_abs(name.clone(), ty.clone(), prefix)),
            tail,
        ));
    }
    if count > 0 && is_implies(goal) {
        let (prem, rest) = dest_implies(goal)?;
        let (prefix, tail) = prefix(&rest, count - 1, params)?;
        return Ok((mk_implies(prem, prefix), tail));
    }
    Ok((mk_free(":goal", prop_t()), goal.clone()))
}

fn specialize(rule: &Thm, params: &[(Name, Typ)], body: &Term, free: &Term) -> Res<Thm> {
    let (pred, arg) = strip_assums_concl(&rule.prop)
        .dest_app()
        .ok_or_else(|| error_exn("Malformed meta_spec"))?;
    let abstract_params = |term: Term| {
        params.iter().rev().fold(term, |term, (name, ty)| {
            mk_abs(name.clone(), ty.clone(), term)
        })
    };
    let predicate = mk_abs(
        free.name().expect("Free").clone(),
        fastype_of(free)?,
        abstract_over(free, &incr_boundvars(1, body)),
    );
    let mut types = empty_ty_env();
    let mut terms = Vec::new();
    for (variable, term) in [
        (head_of(pred), abstract_params(predicate)),
        (head_of(arg), abstract_params(free.clone())),
    ] {
        let ty = fastype_of(&term)?;
        types = match_types(variable.ty().expect("Var"), &ty, &types)?
            .ok_or_else(|| error_exn("Ill-typed meta_spec"))?;
        terms.push(Instantiation {
            variable: mk_var(
                variable.name().expect("Var").clone(),
                variable.index().expect("Var"),
                ty,
            ),
            term,
        });
    }
    Ok(adjust_maxidx(&comp_incr(
        &instantiate(&terms, &instantiate_types(&types, rule))?,
        &asm_rl(),
    )?))
}

pub(super) fn arbitrary_tac(context: &ProofContext, keep: usize, names: &[String]) -> Res<Tactic> {
    if names.is_empty() {
        return Ok(all_tac());
    }
    let mut tactics = Vec::new();
    for name in names {
        let free = read_term(context, name)?;
        if !matches!(&*free, TermNode::Free { .. }) {
            return Err(error_exn(format!("Bad free variable: {name}")));
        }
        let spec = get_fact(&load_logic(), "Pure.meta_spec")?;
        tactics.push(subgoal(move |goal, index| {
            let mut params = Vec::new();
            let (prefix, body) = prefix(goal, keep, &mut params)?;
            if !occs(&free, &body) {
                return Ok(all_tac());
            }
            let lifted = lift_rule(
                &prefix,
                crate::pure::term::maxidx_of_term(&prefix, -1),
                &spec,
            );
            let rule = specialize(&lifted, &params, &body, &free)?;
            Ok(then_tac(
                compose_tac(false, rule, 1)(index),
                resolve_tac(&[asm_rl()])(index),
            ))
        })(1));
    }
    let generalize = every(tactics);
    let miniscope = rewrite(&[symmetric(&norm_hhf_eq())?])?;
    Ok(subgoal(move |goal, index| {
        let mut params = Vec::new();
        prefix(goal, keep, &mut params)?;
        Ok(then_tac(
            generalize.clone(),
            goal_conv(params_conv_n(params.len(), miniscope.clone()))(index),
        ))
    })(1))
}
