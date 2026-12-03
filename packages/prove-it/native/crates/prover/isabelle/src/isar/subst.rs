//! Single-occurrence substitution after Isabelle's Tools/eqsubst.ML and IsaPlanner/rw_inst.ML.
//! Copyright (c) 1986-2025 University of Cambridge, Technische Universitaet Muenchen, and
//! contributors, see LICENSE.

use std::rc::Rc;

use super::method::ProofContext;
use crate::error::{Exception, Res};
use crate::pure::conv::{fconv_rule, imp_cong_rule};
use crate::pure::drule::{triv_forall_equality, zero_var_indexes};
use crate::pure::envir::{Envir, aeconv, empty_envir, norm_term};
use crate::pure::goal::select_goal;
use crate::pure::interrupt::{check_interrupt, check_stack};
use crate::pure::logic::{all_const, dest_equals, list_implies, strip_imp_concl, strip_imp_prems};
use crate::pure::name::{NameContext, variant_name};
use crate::pure::raw_simplifier::SimpContext;
use crate::pure::seq::{
    Seq, chop_seq, empty_seq, flat_seq, make_seq, map_seq, maps_seq, of_cell, seq_of_list,
    single_seq,
};
use crate::pure::tactic::{dresolve_tac, resolve_tac};
use crate::pure::tactical::{Tactic, all_tac, primitive, then_tac};
use crate::pure::term::{
    Name, Term, TermNode, abstract_over, aconv, fastype_of, mk_abs, mk_app, mk_free, mk_var,
    prop_t, subst_bound,
};
use crate::pure::thm::{
    Instantiation, Thm, abstract_rule, assume, beta_conversion, combination, concl_of, equal_elim,
    eta_conversion, forall_elim, generalize, generalize_types_and_terms, implies_elim,
    implies_intr, incr_indexes_thm, instantiate, instantiate_envir, nprems, permute_prems, prem_of,
    prems_of, reflexive, rotate_rule, trivial,
};
use crate::pure::types::{empty_ty_env, unify_types};
use crate::pure::unify::smash_unifiers;
use crate::pure::variable::{FixedVars, used_names};

#[derive(Clone)]
enum Frame {
    Fun(Term),
    Arg(Term),
    Abs(Name, Term),
}

struct Path {
    frame: Frame,
    outer: Option<Rc<Self>>,
}

impl Path {
    fn push(outer: &Option<Rc<Self>>, frame: Frame) -> Option<Rc<Self>> {
        Some(Rc::new(Self {
            frame,
            outer: outer.clone(),
        }))
    }

    fn frames(path: &Option<Rc<Self>>) -> impl Iterator<Item = &Frame> {
        std::iter::successors(path.as_deref(), |node| node.outer.as_deref()).map(|node| &node.frame)
    }
}

#[derive(Clone)]
struct Position {
    target: Term,
    term: Term,
    names: NameContext,
    path: Option<Rc<Path>>,
    assumption: Option<i32>,
}

fn valid_start(mut term: &Term) -> bool {
    loop {
        match &**term {
            TermNode::App { fun, .. } => term = fun,
            TermNode::Abs { body, .. } => term = body,
            TermNode::Var { .. } => return false,
            _ => return true,
        }
    }
}

fn positions(
    target: &Term,
    term: &Term,
    names: &NameContext,
    path: Option<Rc<Path>>,
    assumption: Option<i32>,
    results: &mut Vec<Position>,
) -> Res<()> {
    let _depth = check_stack()?;
    check_interrupt()?;
    if let Some((fun, arg)) = term.dest_app() {
        positions(
            target,
            fun,
            names,
            Path::push(&path, Frame::Fun(arg.clone())),
            assumption,
            results,
        )?;
    }
    if valid_start(term) {
        results.push(Position {
            target: target.clone(),
            names: names.clone(),
            term: term.clone(),
            path: path.clone(),
            assumption,
        });
    }
    match &**term {
        TermNode::App { fun, arg, .. } => {
            positions(
                target,
                arg,
                names,
                Path::push(&path, Frame::Arg(fun.clone())),
                assumption,
                results,
            )?;
        }
        TermNode::Abs { name, ty, body, .. } => {
            let (fresh, names) = variant_name(name, names);
            let free = mk_free(fresh, ty.clone());
            let path = Path::push(&path, Frame::Abs(name.clone(), free.clone()));
            positions(
                target,
                &subst_bound(&free, body),
                &names,
                path,
                assumption,
                results,
            )?;
        }
        _ => {}
    }
    Ok(())
}

fn instantiate_equation(env: &Envir, equation: &Thm) -> Res<Thm> {
    let result = instantiate_envir(env, equation)?;
    equal_elim(&beta_conversion(true, &result.prop)?, &result)
}

impl Position {
    fn apply(&self, env: Envir, rule: &Thm, state: &Thm, params: &[Name]) -> Res<Seq<Thm>> {
        let rule = instantiate_equation(&env, rule)?;
        let bounds = Path::frames(&self.path)
            .filter_map(|frame| match frame {
                Frame::Abs(_, free) => Some(norm_term(&env, free)),
                _ => None,
            })
            .collect::<Res<Vec<_>>>()?;
        let mut conditions = prems_of(&rule);
        if !conditions.is_empty() {
            conditions.extend_from_slice(&bounds);
        }
        let fixed = FixedVars::new(&conditions, self.names.clone())?;
        let norm = |term: &Term| norm_term(&fixed.env, &norm_term(&env, term)?);
        let mut eq = instantiate_equation(&fixed.env, &rule)?;
        let bounds: Vec<_> = bounds
            .iter()
            .rev()
            .map(|v| norm_term(&fixed.env, v))
            .collect::<Res<_>>()?;
        let mut conditions = Vec::new();
        for prem in prems_of(&eq) {
            let all = bounds.iter().rev().fold(prem, |body, v| {
                let ty = v.ty().expect("a Free").clone();
                mk_app(
                    all_const(ty.clone()),
                    mk_abs(
                        v.name().expect("a Free").clone(),
                        ty,
                        abstract_over(v, &body),
                    ),
                )
            });
            let fact = bounds
                .iter()
                .try_fold(assume(all.clone())?, |th, v| forall_elim(v, &th))?;
            eq = implies_elim(&eq, &fact)?;
            conditions.push(all);
        }
        for frame in Path::frames(&self.path) {
            eq = match frame {
                Frame::Fun(arg) => combination(&eq, &reflexive(&norm(arg)?)?)?,
                Frame::Arg(fun) => combination(&reflexive(&norm(fun)?)?, &eq)?,
                Frame::Abs(name, free) => abstract_rule(name, &norm(free)?, &eq)?,
            };
        }
        eq = equal_elim(&beta_conversion(true, &eq.prop)?, &eq)?;
        eq = equal_elim(&eta_conversion(&eq.prop)?, &eq)?;
        let (old, _) = dest_equals(&eq.prop)?;
        if !aeconv(&old, &norm(&self.target)?) {
            return Ok(empty_seq());
        }
        let conversion = if self.assumption.is_some() {
            imp_cong_rule(&reflexive(&old)?, &eq)?
        } else {
            imp_cong_rule(&eq, &reflexive(&old)?)?
        };
        let mut step = equal_elim(&conversion, &trivial(&old)?)?;
        for condition in conditions.iter().rev() {
            step = implies_intr(condition, &step)?;
        }
        let mut frees = fixed.terms;
        frees.extend_from_slice(params);
        step = generalize_types_and_terms(&fixed.types, &frees, step.maxidx + 1, &step)?;
        let index = nprems(state) as i32;
        match self.assumption {
            Some(j) => {
                let prune = super::local_defs::rewrite_goals(&[triv_forall_equality()])?;
                let step = permute_prems(0, -1, &fconv_rule(&prune, &step)?)?;
                let rotated = rotate_rule(j - 1, index, state)?;
                let main = index + conditions.len() as i32;
                Ok(map_seq(
                    move |st| rotate_rule(-j, main, &st),
                    dresolve_tac(&[step])?(index)(rotated)?,
                ))
            }
            None => resolve_tac(&[step])(index)(state.clone()),
        }
    }
}

fn clean_unifiers(unifiers: Seq<Envir>) -> Seq<Envir> {
    make_seq(move || match unifiers.pull() {
        Ok(cell) => Ok(cell.map(|(env, rest)| (env, clean_unifiers(rest)))),
        Err(error) if error.is(Exception::Term) => Ok(None),
        Err(error) => Err(error),
    })
}

fn rewrite(rule: Thm, state: Thm, asm: bool, occurrence: usize) -> Res<Seq<Thm>> {
    let goal = prem_of(&incr_indexes_thm(1, &state)?, nprems(&state) as i32)?;
    let mut terms = vec![&goal, &rule.prop, &state.prop];
    terms.extend(rule.hyps.iter().chain(state.hyps.iter()));
    terms.extend(
        rule.tpairs
            .iter()
            .chain(state.tpairs.iter())
            .flat_map(|(a, b)| [a, b]),
    );
    let mut names = used_names(&terms);
    let mut body = goal;
    let mut params = Vec::new();
    while let Some((all, abs)) = body.dest_app()
        && all.is_const_named("Pure.all")
        && let TermNode::Abs {
            name,
            ty,
            body: inner,
            ..
        } = &**abs
    {
        let (fresh, next) = variant_name(name, &names);
        names = next;
        body = subst_bound(&mk_free(fresh.clone(), ty.clone()), inner);
        params.push(fresh);
    }
    let mut sites = Vec::new();
    if asm {
        for (i, hyp) in strip_imp_prems(&body).iter().enumerate() {
            positions(hyp, hyp, &names, None, Some(i as i32 + 1), &mut sites)?;
        }
    } else {
        positions(
            strip_imp_concl(&body),
            strip_imp_concl(&body),
            &names,
            None,
            None,
            &mut sites,
        )?;
    }
    let (lhs, _) = dest_equals(concl_of(&rule))?;
    let ty = fastype_of(&lhs)?;
    let maxidx = (state.maxidx + 1).max(rule.maxidx);
    let matches = maps_seq(
        move |site: Position| {
            let Some(tyenv) = unify_types(&fastype_of(&site.term)?, &ty, &empty_ty_env())? else {
                return Ok(empty_seq());
            };
            let env = Envir {
                tyenv,
                ..empty_envir(maxidx)
            };
            let unifiers = match smash_unifiers(&[(site.term.clone(), lhs.clone())], &env) {
                Ok(unifiers) => clean_unifiers(unifiers),
                Err(error) if error.is(Exception::Term) => return Ok(empty_seq()),
                Err(error) => return Err(error),
            };
            let Some(first) = unifiers.pull()? else {
                return Ok(empty_seq());
            };
            let (rule, state, params) = (rule.clone(), state.clone(), params.clone());
            Ok(single_seq(maps_seq(
                move |env| site.apply(env, &rule, &state, &params),
                of_cell(Some(first)),
            )))
        },
        seq_of_list(sites),
    );
    Ok(flat_seq(
        chop_seq(occurrence.saturating_sub(1), &matches)?.1,
    ))
}

fn distinct_subgoals(state: Thm) -> Res<Thm> {
    let goals = prems_of(&state);
    let mut unique = Vec::new();
    let mut premises = Vec::new();
    let placeholder = |index: usize| mk_free(format!("g{index}"), prop_t());
    for goal in &goals {
        let index = unique
            .iter()
            .position(|other| aconv(goal, other))
            .unwrap_or_else(|| {
                unique.push(goal.clone());
                unique.len() - 1
            });
        premises.push(placeholder(index));
    }
    if unique.len() == goals.len() {
        return Ok(state);
    }
    let input = list_implies(&premises, placeholder(unique.len()));
    let mut rule = assume(input.clone())?;
    for prem in &premises {
        rule = implies_elim(&rule, &assume(prem.clone())?)?;
    }
    for index in (0..unique.len()).rev() {
        rule = implies_intr(&placeholder(index), &rule)?;
    }
    rule = implies_intr(&input, &rule)?;
    unique.push(concl_of(&state).clone());
    let names: Vec<Name> = (0..unique.len()).map(|i| format!("g{i}").into()).collect();
    rule = generalize(&names, 0, &rule)?;
    let insts: Vec<_> = names
        .into_iter()
        .zip(unique)
        .map(|(name, term)| Instantiation {
            variable: mk_var(name, 0, prop_t()),
            term,
        })
        .collect();
    implies_elim(&instantiate(&insts, &rule)?, &state)
}

pub(super) fn tactic(
    context: &ProofContext,
    rules: &[Thm],
    asm: bool,
    occurrences: &[usize],
) -> Res<Tactic> {
    let simp = SimpContext {
        simpset: context.simpset.clone(),
        bounds: 0,
    };
    let mut equations = Vec::new();
    for rule in rules {
        for equation in (simp.simpset.mk_rews.mk)(rule, &simp)? {
            equations.push(zero_var_indexes(&equation)?);
        }
    }
    let equations = seq_of_list(equations);
    let mut occurrences = occurrences.to_vec();
    occurrences.sort_by(|a, b| b.cmp(a));
    let mut tactic = all_tac();
    for occurrence in occurrences {
        let equations = equations.clone();
        tactic = then_tac(
            tactic,
            Rc::new(move |state| {
                if nprems(&state) == 0 {
                    return Ok(empty_seq());
                }
                Ok(maps_seq(
                    move |rule| rewrite(rule, state.clone(), asm, occurrence),
                    equations.clone(),
                ))
            }),
        );
    }
    Ok(select_goal(then_tac(tactic, primitive(distinct_subgoals)))(
        1,
    ))
}
#[cfg(test)]
mod tests {
    use prove_decide::{Limits, Verdict};

    #[test]
    fn rewrites_the_selected_occurrences_of_an_equation() {
        for (proof, proved) in [
            (r#"shows "a=b" by (subst h, rule refl)"#, true),
            (r#"shows "a=b" by (subst (2) h, rule refl)"#, false),
            (r#"shows "a=a" by (subst (1 2) h, rule refl)"#, true),
            (r#"shows "a=a" by (subst (2) h, rule refl)"#, false),
            (r#"shows "(a=a) = (a=b)" by (subst (1) h, rule refl)"#, true),
            (r#"shows "(a=a) = (a=b)" by (subst (2) h, rule refl)"#, true),
            (r#"shows "a ==> b" by (subst (asm) h, assumption)"#, true),
            (r#"shows "a ==> c" by (subst (asm) h, assumption)"#, false),
            (r#"shows "b=a" by (subst h[symmetric], rule refl)"#, true),
            (
                r#"shows "b ==> a" by (subst (asm) h[symmetric], assumption)"#,
                true,
            ),
            (
                r#"shows "\<And>x. (x=a) = (x=b)" by (subst h, rule refl)"#,
                true,
            ),
            (r#"shows "\<And>a. a=b" by (subst h, rule refl)"#, false),
            (r#"shows "a=c" by (subst h, rule refl)"#, false),
        ] {
            let text = format!(
                r#"theory Subst imports Constant Zenon begin lemma t: fixes a b c assumes h: "a=b" {proof} end"#
            );
            let result = crate::decide(&text, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(
                result.verdict == Verdict::Unsat,
                proved,
                "{proof}: {result:?}"
            );
        }
    }
    #[test]
    fn substitution_unifies_and_preserves_rule_conditions() {
        for (statement, proved) in [
            (
                r#"assumes h: "c ==> a=b" shows "c ==> a=b" by (subst h, assumption, rule refl)"#,
                true,
            ),
            (
                r#"assumes h: "c ==> a=b" shows "a=b" by (subst h, rule refl)"#,
                false,
            ),
            (
                r#"assumes h: "c ==> a=b" shows "a ==> c ==> b" by (subst (asm) h, assumption, assumption)"#,
                true,
            ),
            (
                r#"assumes h: "a ==> a=b" shows "a ==> b" by (subst (asm) h, assumption, assumption)"#,
                false,
            ),
            (
                r#"assumes h: "c ==> a=b" shows "c ==> a=a" by (subst (1 2) h, assumption, rule refl)"#,
                true,
            ),
            (
                r#"assumes h: "\<And>x. x=x ==> (x=a)=(x=b)" shows "\<forall>x : (x=a)=(x=b)" by (subst h, rule refl, rule allI, rule refl)"#,
                true,
            ),
            (
                r#"assumes h: "\<And>x. x=c ==> (x=a)=(x=b)" shows "\<forall>x : (x=a)=(x=b)" by (subst h, rule refl, rule allI, rule refl)"#,
                false,
            ),
            (
                r#"assumes h: "\<And>p. p ==> a=b" shows "a=b" by (subst h, rule trueI, rule refl)"#,
                true,
            ),
            (
                r#"assumes h: "\<And>P. P(a)=P(b)" shows "(a=c)=(b=c)" by (subst h, rule refl)"#,
                true,
            ),
            (
                r#"assumes h: "\<And>P. P(a)=P(b)" shows "c=d" by (subst h, rule refl)"#,
                false,
            ),
            (
                r#"assumes h: "(a=b)=(a=a)" shows "\<exists>x : a=x" by (rule exI, subst h, rule refl)"#,
                true,
            ),
            (
                r#"assumes h: "a=b" shows "\<exists>x : x=d" by (rule exI, subst h, rule refl)"#,
                false,
            ),
            (
                r#"assumes h: "(a=b)=(a=a)" shows "\<exists>x : (a=x) \<and> (x=c)" by (rule exI, rule conjI, subst h, rule refl, rule refl)"#,
                false,
            ),
            (
                r#"assumes h: "a=b ==> (b=c)=(a=c)" shows "a=b ==> (b=c)=(a=c)" by (subst h, assumption, rule refl)"#,
                true,
            ),
            (
                r#"assumes h: "\<And>x. x=x ==> (x=a)=(x=b)" shows "\<And>x. (x=a)=(x=b)" by (subst h, rule refl, rule refl)"#,
                true,
            ),
        ] {
            let text = format!(
                r#"theory Subst imports Constant Zenon begin lemma t: fixes a b c d {statement} end"#
            );
            let result = crate::decide(&text, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(
                result.verdict == Verdict::Unsat,
                proved,
                "{statement}: {result:?}"
            );
        }
    }
}
