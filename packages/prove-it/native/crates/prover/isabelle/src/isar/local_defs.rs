//! The `unfold` method from Isabelle2025's Pure/Isar/local_defs.ML and Drule.abs_def.
//! Copyright (c) 1986-2025 University of Cambridge, Technische Universitaet Muenchen,
//! and contributors, see LICENSE.

use std::rc::Rc;

use crate::error::{Exception, Res};
use crate::pure::conv::{Conversion, fconv_rule, prems_conv};
use crate::pure::logic::dest_equals;
use crate::pure::raw_simplifier::{CongName, SimpContext, add_simps, cong_key, empty_simpset};
use crate::pure::rewriter::{RewriteMode, rewrite_conv, simple_prover};
use crate::pure::seq::single_seq;
use crate::pure::table::update_table;
use crate::pure::tactical::Tactic;
use crate::pure::term::{Term, TermNode, aconv};
use crate::pure::thm::{
    Thm, abstract_rule, beta_conversion, eta_conversion, symmetric, transitive,
};
use crate::tla::classical_setup::get_fact;
use crate::tla::logic::load_logic;

fn init_simpset(rules: &[Thm]) -> Res<SimpContext> {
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

fn rewrite_goals(rules: &[Thm]) -> Res<Conversion> {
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

pub(super) fn unfold_tac(definitions: &[Thm]) -> Res<Tactic> {
    let convert = meta_rewrite_conv()?;
    let rules = definitions
        .iter()
        .map(|th| fconv_rule(&convert, th))
        .collect::<Res<Vec<_>>>()?;
    let abstracted = rules
        .iter()
        .map(|rule| match abs_def(rule) {
            Err(error) if error.is(Exception::Term) || error.is(Exception::Thm) => Ok(rule.clone()),
            result => result,
        })
        .collect::<Res<Vec<_>>>()?;
    let first = rewrite_goals(&rules)?;
    let second = rewrite_goals(&abstracted)?;
    Ok(Rc::new(move |state| {
        Ok(single_seq(fconv_rule(
            &second,
            &fconv_rule(&first, &state)?,
        )?))
    }))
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
