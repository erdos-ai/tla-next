//! Iff and congruence declarations from Provers/clasimp.ML, Pure/raw_simplifier.ML
//! and Isabelle/TLA+'s simplifier_setup.ML.

use super::*;
use crate::error::Exception;
use crate::pure::drule::zero_var_indexes;
use crate::pure::logic::{dest_equals, dest_implies};
use crate::pure::raw_simplifier::{cong_key, cong_name};
use crate::pure::seq::seq_head;
use crate::pure::table::{delete_table, table_entries, update_table};
use crate::pure::term::{aconv, head_of, mk_free, prop_t, strip_comb};
use crate::pure::thm::{
    assume, combination, concl_of, equal_elim, generalize, implies_elim, implies_intr,
    permute_prems, prem_of, prems_of, reflexive, rs, symmetric,
};
use crate::tla::classical_setup::get_fact;
use crate::tla::logic::load_logic;

fn heap_fact(name: &str) -> Res<Thm> {
    get_fact(&load_logic(), &format!("PredicateLogic.{name}"))
}

fn iff_rules(rule: &Thm) -> Res<Vec<(bool, Thm)>> {
    let rotated = |name| {
        zero_var_indexes(&permute_prems(
            0,
            nprems(rule) as i32,
            &rs(rule, &heap_fact(name)?)?,
        )?)
    };
    let iff = || -> Res<_> {
        Ok(vec![
            (false, rotated("iffD2")?),
            (true, make_elim(&rotated("iffD1")?)?),
        ])
    };
    match iff() {
        Err(e) if e.is(Exception::Thm) => match rotated("notE") {
            Ok(negated) => Ok(vec![(true, negated)]),
            Err(e) if e.is(Exception::Thm) => Ok(vec![(false, rule.clone())]),
            Err(e) => Err(e),
        },
        result => result,
    }
}

pub(super) fn iff(
    context: &mut ProofContext,
    simp: &mut SimpContext,
    kind: ModifierKind,
    fact: &Thm,
) -> Res<()> {
    let safe = nprems(fact) == 0;
    for (elim, rule) in iff_rules(fact)? {
        let claset = match kind {
            ModifierKind::IffDel => delete_rule(&context.classical, &rule)?,
            _ if safe => add_safe_rule(&context.classical, &rule, elim)?,
            _ if elim => add_unsafe_elim(&context.classical, &rule)?,
            _ => add_unsafe_intro(&context.classical, &rule)?,
        };
        context.classical = with_claset(&context.classical, claset);
    }
    let rules = std::slice::from_ref(fact);
    simp.simpset = match kind {
        ModifierKind::IffDel => delete_simps(simp, rules, false)?,
        _ => add_simps(simp, rules)?,
    };
    context.simpset = simp.simpset.clone();
    Ok(())
}

fn lifted_equality(prem: &Term, base: &Thm, definition: &Thm) -> Res<Thm> {
    let mut current = strip_assums_concl(prem);
    let mut rule = base.clone();
    let mut names = Vec::new();
    while let Some((fun, body)) = current.dest_app()
        && fun
            .dest_app()
            .is_some_and(|(head, _)| head.is_const_named("PredicateLogic.simp_implies"))
    {
        let name: Name = format!(":cong{}", names.len()).into();
        let p = mk_free(name.clone(), prop_t());
        names.push(name);
        rule = crate::pure::variable::trade(
            |rule| {
                let (a, b) = dest_implies(&rule.prop)?;
                let conv =
                    |t| combination(&combination(definition, &reflexive(&p)?)?, &reflexive(t)?);
                let ab = conv(&a)?;
                let premise = dest_equals(&ab.prop)?.0;
                let a = implies_elim(
                    &equal_elim(&ab, &assume(premise.clone())?)?,
                    &assume(p.clone())?,
                )?;
                let bprop = implies_intr(&p, &implies_elim(&rule, &a)?)?;
                let result = equal_elim(&symmetric(&conv(&b)?)?, &bprop)?;
                Ok(vec![implies_intr(&premise, &result)?])
            },
            &rule,
        )?
        .remove(0);
        current = body;
    }
    generalize(&names, rule.maxidx + 1, &rule)
}

fn meta_cong(rule: &Thm) -> Res<Thm> {
    let base = heap_fact("meta_to_obj_eq")?;
    let definition = heap_fact("simp_implies_def")?;
    let mut rule = rule.clone();
    for i in (1..=nprems(&rule) as i32).rev() {
        let lift = lifted_equality(&prem_of(&rule, i)?, &base, &definition)?;
        if let Some(resolved) = seq_head(&resolve_tac(&[lift])(i)(rule.clone())?)? {
            rule = resolved;
        }
    }
    let meta = match rs(&rule, &heap_fact("eq_reflection")?) {
        Err(e) if e.is(Exception::Thm) && is_equals(concl_of(&rule)) => rule,
        Err(e) if e.is(Exception::Thm) => {
            return Err(error_exn(
                "Conclusion of congruence rules must use =-equality",
            ));
        }
        result => result?,
    };
    zero_var_indexes(&meta)
}

fn distinct(terms: &[Term]) -> bool {
    terms
        .iter()
        .enumerate()
        .all(|(i, t)| !terms[..i].iter().any(|p| aconv(t, p)))
}

fn full_cong(rule: &Thm) -> bool {
    let Ok((lhs, rhs)) = dest_equals(concl_of(rule)) else {
        return false;
    };
    let (f, xs) = strip_comb(&lhs);
    let (g, ys) = strip_comb(&rhs);
    if !aconv(&f, &g) || xs.len() != ys.len() || !distinct(&[xs.as_slice(), ys.as_slice()].concat())
    {
        return false;
    }
    let mut pairs: Vec<_> = xs.into_iter().zip(ys).collect();
    for prem in prems_of(rule) {
        let Ok((lhs, rhs)) = dest_equals(strip_assums_concl(&prem)) else {
            return false;
        };
        let (x, args) = strip_comb(&lhs);
        let (y, other_args) = strip_comb(&rhs);
        if !x.is_var()
            || !args.iter().all(|a| a.is_bound())
            || !distinct(&args)
            || args.len() != other_args.len()
            || !args.iter().zip(other_args).all(|(a, b)| aconv(a, &b))
        {
            return false;
        }
        let Some(i) = pairs.iter().position(|(a, b)| aconv(a, &x) && aconv(b, &y)) else {
            return false;
        };
        pairs.remove(i);
    }
    pairs.is_empty()
}

pub(super) fn congruence(simpset: &mut Simpset, fact: &Thm, delete: bool) -> Res<()> {
    let rule = meta_cong(fact)?;
    let (lhs, _) = dest_equals(concl_of(&rule))?;
    let name = cong_name(head_of(&lhs))
        .ok_or_else(|| error_exn("Congruence must start with a constant or free variable"))?;
    if delete {
        simpset.congs = delete_table(&simpset.congs, &cong_key(&name));
        let mut weak = Vec::new();
        for (_, rule) in table_entries(&simpset.congs) {
            if !full_cong(&rule) {
                let (lhs, _) = dest_equals(concl_of(&rule))?;
                if let Some(name) = cong_name(head_of(&lhs)) {
                    weak.push(name);
                }
            }
        }
        simpset.weak_congs = weak.into();
    } else {
        if !full_cong(&rule) {
            let mut weak = simpset.weak_congs.to_vec();
            weak.insert(0, name.clone());
            simpset.weak_congs = weak.into();
        }
        simpset.congs = update_table(&simpset.congs, cong_key(&name), rule);
    }
    Ok(())
}
