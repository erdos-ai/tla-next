//! Local definitions and folding/unfolding from Isabelle2025's Pure/Isar/local_defs.ML and Drule.abs_def.
//! Copyright (c) 1986-2025 University of Cambridge, Technische Universitaet Muenchen,
//! and contributors, see LICENSE.

use std::collections::BTreeMap;
use std::rc::Rc;

use super::binds::BindContext;
use super::structured::StatedProp;
use crate::error::{Exception, Res, error_exn};
use crate::pure::conv::{Conversion, fconv_rule, prems_conv};
use crate::pure::logic::{dest_equals, mk_equals, occs};
use crate::pure::raw_simplifier::{CongName, SimpContext, add_simps, cong_key, empty_simpset};
use crate::pure::rewriter::{RewriteMode, rewrite_conv, simple_prover};
use crate::pure::seq::single_seq;
use crate::pure::table::update_table;
use crate::pure::tactical::Tactic;
use crate::pure::term::{Term, TermNode, aconv};
use crate::pure::thm::{
    Thm, abstract_rule, assume, beta_conversion, equal_elim, eta_conversion, forall_elim,
    forall_intr, implies_elim, implies_intr, reflexive, symmetric, transitive,
};
use crate::tla::classical_setup::get_fact;
use crate::tla::logic::load_logic;

#[derive(Clone)]
pub(super) struct Definition {
    lhs: Term,
    rhs: Term,
    equality: Term,
}

impl Definition {
    pub(super) fn read(
        binds: &mut BindContext,
        variable: &str,
        equation: &StatedProp,
    ) -> Res<(Self, Thm)> {
        binds.add_fixes(&[(variable.to_owned(), None)])?;
        let prop = binds.read_propp(std::slice::from_ref(equation))?.remove(0);
        let conversion = meta_rewrite_conv()?(&prop)?;
        let (_, equality) = dest_equals(&conversion.prop)?;
        let (lhs, rhs) = dest_equals(&equality)
            .map_err(|_| error_exn("Local definition must be an equation"))?;
        if !matches!(&*lhs, TermNode::Free { name, .. } if name.as_ref() == variable)
            || occs(&lhs, &rhs)
        {
            return Err(error_exn("Malformed local definition"));
        }
        binds.declare_term(&prop);
        let fact = equal_elim(&symmetric(&conversion)?, &assume(equality.clone())?)?;
        Ok((Self { lhs, rhs, equality }, fact))
    }

    pub(super) fn fixed(lhs: Term, rhs: Term) -> Res<(Self, Thm)> {
        let equality = mk_equals(lhs.clone(), rhs.clone())?;
        let fact = assume(equality.clone())?;
        Ok((Self { lhs, rhs, equality }, fact))
    }

    pub(super) fn export(&self, thm: &Thm) -> Res<Thm> {
        let discharged = implies_intr(&self.equality, thm)?;
        let expanded = forall_elim(&self.rhs, &forall_intr(&self.lhs, &discharged)?)?;
        implies_elim(&expanded, &reflexive(&self.rhs)?)
    }
}

pub(super) fn init_simpset(rules: &[Thm]) -> Res<SimpContext> {
    let mut context = SimpContext {
        simpset: empty_simpset(),
        bounds: 0,
    };
    context.simpset = add_simps(&context, rules)?;
    Ok(context)
}

fn meta_rewrite_conv() -> Res<Conversion> {
    let logic = load_logic();
    let rules = [
        "PredicateLogic.atomize_eq",
        "PredicateLogic.atomize_imp",
        "PredicateLogic.atomize_all",
    ]
    .iter()
    .map(|name| symmetric(&get_fact(&logic, name)?))
    .collect::<Res<Vec<_>>>()?;
    let mut context = init_simpset(&rules)?;
    let equals = CongName {
        is_const: true,
        name: "Pure.eq".into(),
    };
    let congruence = get_fact(&logic, "Pure.equals_cong")?;
    context.simpset.congs = update_table(&context.simpset.congs, cong_key(&equals), congruence);
    context.simpset.weak_congs = Rc::from([equals]);
    Ok(rewrite_conv(
        RewriteMode {
            simprem: false,
            useprem: false,
            mutsimp: false,
        },
        Rc::new(|_, _| Ok(None)),
        context,
    ))
}

fn contract_lhs(rule: &Thm) -> Res<Thm> {
    let (lhs, _) = dest_equals(&rule.prop)?;
    let beta = beta_conversion(true, &lhs)?;
    let (_, reduced) = dest_equals(&beta.prop)?;
    let conversion = transitive(&beta, &eta_conversion(&reduced)?)?;
    transitive(&symmetric(&conversion)?, rule)
}

/// Drule.abs_def also exposes a definition at a partially applied occurrence.
fn abs_def(rule: &Thm) -> Res<Thm> {
    let mut rule = contract_lhs(rule)?;
    let (lhs, _) = dest_equals(&rule.prop)?;
    let mut args = Vec::<&Term>::new();
    let mut head = &lhs;
    while let Some((fun, arg)) = head.dest_app() {
        if !arg.is_var() {
            break;
        }
        args.retain(|v| !aconv(v, arg));
        args.push(arg);
        head = fun;
    }
    for var in args {
        if let TermNode::Var { name, .. } = &**var {
            rule = abstract_rule(name, var, &rule)?;
        }
    }
    contract_lhs(&rule)
}

pub(super) fn rewrite_goals(rules: &[Thm]) -> Res<Conversion> {
    Ok(prems_conv(rewrite_conv(
        RewriteMode {
            simprem: true,
            useprem: true,
            mutsimp: true,
        },
        Rc::new(simple_prover),
        init_simpset(rules)?,
    )))
}

#[derive(Clone, Copy)]
pub(super) enum Direction {
    Fold,
    Unfold,
}

impl Direction {
    fn rules(self, definitions: &[Thm]) -> Res<Vec<Vec<Thm>>> {
        let convert = meta_rewrite_conv()?;
        let rules = definitions
            .iter()
            .map(|th| fconv_rule(&convert, th))
            .collect::<Res<Vec<_>>>()?;
        match self {
            Self::Unfold => {
                let abstracted = rules
                    .iter()
                    .map(|rule| match abs_def(rule) {
                        Err(error) if error.is(Exception::Term) || error.is(Exception::Thm) => {
                            Ok(rule.clone())
                        }
                        result => result,
                    })
                    .collect::<Res<Vec<_>>>()?;
                Ok(vec![rules, abstracted])
            }
            Self::Fold => {
                fn depth(term: &Term) -> usize {
                    match &**term {
                        TermNode::Abs { body, .. } => 1 + depth(body),
                        TermNode::App { fun, arg, .. } => 1 + depth(fun).max(depth(arg)),
                        _ => 0,
                    }
                }
                let mut groups = BTreeMap::<usize, Vec<Thm>>::new();
                for rule in rules {
                    let reversed = symmetric(&rule)?;
                    let (lhs, _) = dest_equals(&reversed.prop)?;
                    groups.entry(depth(&lhs)).or_default().push(reversed);
                }
                Ok(groups.into_values().rev().collect())
            }
        }
    }

    pub(super) fn tactic(self, definitions: &[Thm]) -> Res<Tactic> {
        let conversions = self
            .rules(definitions)?
            .iter()
            .map(|rules| rewrite_goals(rules))
            .collect::<Res<Vec<_>>>()?;
        Ok(Rc::new(move |state| {
            Ok(single_seq(
                conversions
                    .iter()
                    .try_fold(state, |th, conv| fconv_rule(conv, &th))?,
            ))
        }))
    }

    pub(super) fn rewrite_rule(self, definitions: &[Thm], thm: &Thm) -> Res<Thm> {
        if definitions.is_empty() {
            return Ok(thm.clone());
        }
        self.rules(definitions)?
            .iter()
            .try_fold(thm.clone(), |th, rules| {
                let conv = rewrite_conv(
                    RewriteMode {
                        simprem: true,
                        useprem: false,
                        mutsimp: false,
                    },
                    Rc::new(simple_prover),
                    init_simpset(rules)?,
                );
                fconv_rule(&conv, &th)
            })
    }
}

#[cfg(test)]
mod tests {
    use prove_decide::{Limits, Verdict};

    #[test]
    fn unfolds_partial_definitions_and_local_object_equalities() {
        for (lemma, expected) in [
            (
                r#"lemma goal: shows "bAll == (\<lambda>A P. (\\A x : ((x \\in A) => P(x))))" by (unfold bAll_def)"#,
                Verdict::Unsat,
            ),
            (
                r#"lemma goal: fixes x y assumes def: "x = y" shows "x == y" by (unfold def)"#,
                Verdict::Unsat,
            ),
            (
                r#"lemma goal: shows "TRUE" by (unfold bAll_def, auto)"#,
                Verdict::Unknown,
            ),
        ] {
            let theory = format!("theory Unfold imports Constant Zenon begin\n{lemma}\nend\n");
            let decision = crate::decide(&theory, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(decision.verdict, expected, "{lemma}");
        }
    }
}
