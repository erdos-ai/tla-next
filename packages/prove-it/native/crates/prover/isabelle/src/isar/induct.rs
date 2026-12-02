//! Case analysis and set induction from Isabelle's Tools/induct.ML and the rules of Isabelle/TLA+.
//! Copyright (c) 1986-2025 University of Cambridge, Technische Universitaet Muenchen, and
//! contributors, see LICENSE.

use std::rc::Rc;

use super::attributes::instantiate_terms;
use super::local_defs::init_simpset;
use super::method::{ProofContext, norm_hhf_tac, resolve_fact};
use super::proof::insert_tac;
use super::structured::FactRef;
use crate::error::{Error, Res, error_exn};
use crate::pure::drule::multi_resolves;
use crate::pure::envir::empty_tenv;
use crate::pure::logic::strip_assums_concl;
use crate::pure::pattern::matches;
use crate::pure::rewriter::{RewriteMode, generic_rewrite_goal_tac};
use crate::pure::seq::{maps_seq, single_seq};
use crate::pure::tactic::resolve_tac;
use crate::pure::tactical::{GoalTactic, Tactic, determ, first, then_all_new, then_goal, then_tac};
use crate::pure::term::{Term, aconv, fold_vars};
use crate::pure::thm::{Thm, concl_of, major_prem_of, prem_of, prems_of};
use crate::pure::types::empty_ty_env;
use crate::tla::classical_setup::get_fact;
use crate::tla::logic::load_logic;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Cases,
    Induct,
}

impl Kind {
    fn registered(self) -> [&'static str; 3] {
        match self {
            Self::Cases => ["Tuples.seqCases", "Integers.intCases", "Integers.natCases"],
            Self::Induct => [
                "Tuples.seqInduct",
                "Integers.intInductE",
                "Integers.natInductE",
            ],
        }
    }

    fn variable(self, rule: &Thm) -> Res<Term> {
        let tm = match self {
            Self::Cases => prem_of(rule, 1)?,
            Self::Induct => concl_of(rule).clone(),
        };
        let vars = fold_vars(
            &mut |var, mut vars: Vec<Term>| {
                vars.retain(|prev| !aconv(var, prev));
                vars.push(var.clone());
                vars
            },
            &tm,
            Vec::new(),
        );
        let var = match self {
            Self::Cases => vars.into_iter().next(),
            Self::Induct => vars.into_iter().next_back(),
        };
        var.ok_or_else(|| error_exn("Rule has fewer variables than instantiations given"))
    }
}

fn elim_rule(rule: &Thm) -> bool {
    let concl = concl_of(rule);
    let body = concl
        .dest_app()
        .filter(|(head, _)| head.is_const_named("PredicateLogic.Trueprop"))
        .map_or(concl, |(_, body)| body);
    body.is_var()
        && prems_of(rule)
            .iter()
            .any(|prem| aconv(concl, strip_assums_concl(prem)))
}

fn rewrite(names: &[&str]) -> Res<GoalTactic> {
    let logic = load_logic();
    let mut rules = Vec::new();
    for name in names {
        rules.extend(
            logic
                .facts
                .get(*name)
                .ok_or_else(|| error_exn(format!("Undefined fact: {name}")))?
                .iter()
                .cloned(),
        );
    }
    let context = init_simpset(&rules)?;
    Ok(Rc::new(move |index| {
        generic_rewrite_goal_tac(
            RewriteMode {
                simprem: true,
                useprem: false,
                mutsimp: false,
            },
            Rc::new(|_, _| Ok(None)),
            &context,
            index,
        )
    }))
}

fn apply_rule(kind: Kind, rule: Thm, consumed: &[Thm], inserted: &[Thm]) -> Res<Tactic> {
    let insert = insert_tac(inserted, 1)?;
    let rules = if consumed.is_empty() {
        single_seq(rule)
    } else {
        multi_resolves(consumed, &[rule])
    };
    let (before, after) = if kind == Kind::Induct {
        let atomize = rewrite(&["PredicateLogic.cases_atomize"])?;
        let rulify = then_goal(
            rewrite(&[
                "PredicateLogic.cases_rulify'",
                "Pure.all_conjunction",
                "Pure.imp_conjunction",
            ])?,
            then_goal(
                rewrite(&["PredicateLogic.cases_rulify_fallback"])?,
                norm_hhf_tac()?,
            ),
        );
        (then_tac(insert, atomize(1)), Some(rulify))
    } else {
        (insert, None)
    };
    Ok(Rc::new(move |state| {
        let after = after.clone();
        let before = before.clone();
        Ok(maps_seq(
            move |rule| {
                let resolve = resolve_tac(&[rule]);
                let tactic = match &after {
                    Some(after) => then_all_new(resolve, after.clone())(1),
                    None => resolve(1),
                };
                then_tac(before.clone(), tactic)(state.clone())
            },
            rules.clone(),
        ))
    }))
}

pub(super) enum CaseRule<'a> {
    Custom(&'a Thm),
    Registered,
    Default,
}

pub(super) fn select_case_rule(facts: &[Thm]) -> Res<CaseRule<'_>> {
    if let Some(first) = facts.first() {
        if elim_rule(first) {
            return Ok(CaseRule::Custom(first));
        }
        let logic = load_logic();
        for name in Kind::Cases.registered() {
            let rule = get_fact(&logic, name)?;
            if matches(
                &major_prem_of(&rule)?,
                concl_of(first),
                &empty_ty_env(),
                &empty_tenv(),
            )? {
                return Ok(CaseRule::Registered);
            }
        }
    }
    Ok(CaseRule::Default)
}

pub(super) fn default_case_rule(context: &ProofContext, term: Option<&str>) -> Res<Thm> {
    let rule = get_fact(&load_logic(), "PredicateLogic.case_split")?;
    instantiate_rule(context, Kind::Cases, rule, term)
}

fn instantiate_rule(context: &ProofContext, kind: Kind, rule: Thm, term: Option<&str>) -> Res<Thm> {
    let Some(term) = term.filter(|term| *term != "_") else {
        return Ok(rule);
    };
    if kind == Kind::Induct
        && !matches!(&*super::inner_syntax::parse_term(term)?, super::inner_syntax::Ast::Name(name) if context.bind_context.fixed.contains(name) || context.bind_context.fixed_types.contains_key(name))
    {
        return Err(Error::Unsupported(
            "Isabelle's induction on a locally defined term".into(),
        ));
    }
    let variable = kind.variable(&rule)?;
    instantiate_terms(context, &rule, vec![(variable, term.into())])
}

pub(super) fn explicit_method(
    context: &ProofContext,
    kind: Kind,
    term: Option<&str>,
    reference: &FactRef,
    facts: &[Thm],
) -> Res<Tactic> {
    let rules = resolve_fact(context, reference)?;
    let [rule] = rules.as_slice() else {
        return Err(error_exn("Expected a single rule"));
    };
    let logic = load_logic();
    let registered = kind.registered().iter().any(|name| {
        logic
            .facts
            .get(*name)
            .is_some_and(|ts| ts.iter().any(|th| Thm::ptr_eq(rule, th)))
    });
    if kind == Kind::Induct && !registered {
        return Err(Error::Unsupported(
            "Isabelle's induction with a custom rule".into(),
        ));
    }
    if !registered
        && !facts.is_empty()
        && !Thm::ptr_eq(rule, &get_fact(&logic, "PredicateLogic.case_split")?)
    {
        return Err(Error::Unsupported(
            "Isabelle's cases rule consumption with chained facts".into(),
        ));
    }
    if kind == Kind::Induct && facts.is_empty() {
        return Err(Error::Unsupported(
            "Isabelle's internalization of unconsumed induction premises".into(),
        ));
    }
    let consumed = usize::from(registered && !facts.is_empty());
    let rule = instantiate_rule(context, kind, rule.clone(), term)?;
    Ok(determ(apply_rule(
        kind,
        rule,
        &facts[..consumed],
        &facts[consumed..],
    )?))
}

pub(super) fn method(
    context: &ProofContext,
    kind: Kind,
    term: Option<&str>,
    facts: &[Thm],
) -> Res<Tactic> {
    let logic = load_logic();
    let mut candidates = Vec::new();
    if kind == Kind::Cases && facts.first().is_some_and(elim_rule) {
        candidates.push((
            instantiate_rule(context, kind, facts[0].clone(), term)?,
            &facts[1..],
            0,
        ));
    } else {
        if let Some(major) = facts.first() {
            for name in kind.registered() {
                let rule = get_fact(&logic, name)?;
                if matches(
                    &major_prem_of(&rule)?,
                    concl_of(major),
                    &empty_ty_env(),
                    &empty_tenv(),
                )? {
                    candidates.push((instantiate_rule(context, kind, rule, term)?, facts, 1));
                }
            }
        }
        if kind == Kind::Cases {
            candidates.push((default_case_rule(context, term)?, facts, 0));
        }
    }
    let mut tactics = Vec::new();
    for (rule, facts, count) in candidates {
        tactics.push(apply_rule(kind, rule, &facts[..count], &facts[count..])?);
    }
    Ok(determ(first(tactics)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isar::statement::{read_checking_statement, theory_scope};
    use crate::isar::structured::{TheoryCommand, parse_checking_theory};

    #[test]
    fn splits_and_inducts_with_the_registered_rules() {
        for (statement, proved) in [
            (
                r#"fixes n assumes h: "n \<in> Int" shows "n = 0 \<or> (\<exists>m \<in> Nat : n=succ[m]) \<or> (\<exists>m \<in> Nat : n = -succ[m])" using h by (cases, auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Int" shows "n=n" using h by (induct, auto)"#,
                true,
            ),
            (
                r#"fixes s S assumes h: "s \<in> Seq(S)" shows "s=s" using h by (cases, auto)"#,
                true,
            ),
            (
                r#"fixes s S assumes h: "s \<in> Seq(S)" shows "s=s" using h by (induct s, auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" and p: "n=0" shows "n=0" using h p by (induct, auto)"#,
                true,
            ),
            (
                r#"fixes A shows "A \<or> \<not>A" by (cases A, auto)"#,
                true,
            ),
            (r#"fixes A shows "A" by (cases A, auto)"#, false),
            (
                r#"fixes A shows "A \<or> \<not>A" by (cases A rule: case_split; auto)"#,
                true,
            ),
            (
                r#"fixes A shows "A" by (cases A rule: case_split; auto)"#,
                false,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=0 \<or> (\<exists>m \<in> Nat : n=succ[m])" using h by (cases, auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=0 \<or> (\<exists>m \<in> Nat : n=succ[m])" using h by (induct n, auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=n" using h by (induct n rule: natInductE; auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=0" using h by (induct, auto)"#,
                false,
            ),
            (r#"fixes n shows "n=n" by (induct n, auto)"#, false),
        ] {
            let text =
                format!("theory Rules imports Constant Zenon begin lemma t: {statement} end");
            let theory = parse_checking_theory(&text).unwrap();
            let [TheoryCommand::Lemma(lemma)] = &theory.commands[..] else {
                panic!("one lemma")
            };
            let scope = theory_scope(&load_logic(), &theory.name, &[]).unwrap();
            let (goal, binds, named) = read_checking_statement(Rc::new(scope), lemma).unwrap();
            let result = crate::isar::execution::prove(
                &crate::tla::context::load_proof_context().unwrap(),
                &binds,
                &named,
                &goal.conclusion,
                &lemma.using,
                &lemma.proof,
            );
            match result {
                Ok(thm) => {
                    assert!(proved, "{statement}");
                    assert!(aconv(&thm.prop, &goal.conclusion));
                    assert!(
                        thm.hyps
                            .iter()
                            .all(|h| goal.assumptions.iter().any(|a| aconv(a, h)))
                    );
                }
                Err(error) => assert!(!proved, "{statement}: {error:?}"),
            }
        }
    }
}
