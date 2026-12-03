//! The balanced goals and projections of Pure/conjunction.ML.

use crate::error::{Res, error_exn};
use crate::pure::seq::single_seq;
use crate::pure::tactic::resolve_tac;
use crate::pure::tactical::Tactic;
use crate::pure::term::{Term, fun_ts, list_comb, mk_const, mk_var, prop_t};
use crate::pure::thm::{Instantiation, Thm, implies_elim, instantiate, prems_of};
use crate::tla::classical_setup::get_fact;
use crate::tla::logic::load_logic;

pub(super) fn balanced(props: &[Term]) -> Term {
    if let [prop] = props {
        return prop.clone();
    }
    let (left, right) = props.split_at(props.len() / 2);
    let conjunction = mk_const("Pure.conjunction", fun_ts(&[prop_t(), prop_t()], prop_t()));
    list_comb(conjunction, &[balanced(left), balanced(right)])
}

pub(super) fn statement(groups: &[(Option<String>, usize)], props: &[Term]) -> Res<Term> {
    if props.is_empty() {
        return Err(error_exn("No local propositions"));
    }
    if let [prop] = props {
        return Ok(prop.clone());
    }
    let mut rest = props;
    let mut group_props = Vec::with_capacity(groups.len());
    for (_, count) in groups {
        let (group, next) = rest
            .split_at_checked(*count)
            .filter(|(group, _)| !group.is_empty())
            .ok_or_else(|| error_exn("Missing local proposition"))?;
        group_props.push(balanced(group));
        rest = next;
    }
    if !rest.is_empty() {
        return Err(error_exn("Missing proposition group"));
    }
    Ok(balanced(&group_props))
}

pub(super) fn parts(term: &Term) -> Option<(&Term, &Term)> {
    let (applied, right) = term.dest_app()?;
    let (head, left) = applied.dest_app()?;
    head.is_const_named("Pure.conjunction")
        .then_some((left, right))
}

pub(super) fn dest_conjunctions(term: Term, result: &mut Vec<Term>) {
    if let Some((left, right)) = parts(&term) {
        dest_conjunctions(left.clone(), result);
        dest_conjunctions(right.clone(), result);
    } else {
        result.push(term);
    }
}

fn split(goal: Thm, prop: &Term, index: i32) -> Res<Thm> {
    let Some((left, right)) = parts(prop) else {
        return Ok(goal);
    };
    let intro = get_fact(&load_logic(), "Pure.conjunctionI")?;
    let (next, _) = resolve_tac(&[intro])(index)(goal)?
        .pull()?
        .ok_or_else(|| error_exn("Failed to split conjunction"))?;
    split(split(next, right, index + 1)?, left, index)
}

pub(super) fn preparation() -> Tactic {
    std::rc::Rc::new(|mut goal| {
        for (i, prop) in prems_of(&goal).iter().enumerate().rev() {
            goal = split(goal, prop, i as i32 + 1)?;
        }
        Ok(single_seq(goal))
    })
}

pub(crate) fn results(thm: Thm, groups: &[(Option<String>, usize)]) -> Res<Vec<Thm>> {
    fn project(thm: Thm, count: usize, rules: &[Thm], facts: &mut Vec<Thm>) -> Res<()> {
        if count == 1 {
            facts.push(thm);
            return Ok(());
        }
        let (a, b) = parts(&thm.prop).ok_or_else(|| error_exn("Expected conjunction"))?;
        let insts = [
            Instantiation {
                variable: mk_var("A", 0, prop_t()),
                term: a.clone(),
            },
            Instantiation {
                variable: mk_var("B", 0, prop_t()),
                term: b.clone(),
            },
        ];
        let left = count / 2;
        for (rule, count) in rules.iter().zip([left, count - left]) {
            project(
                implies_elim(&instantiate(&insts, rule)?, &thm)?,
                count,
                rules,
                facts,
            )?;
        }
        Ok(())
    }
    let logic = load_logic();
    let rules = [
        get_fact(&logic, "Pure.conjunctionD1")?,
        get_fact(&logic, "Pure.conjunctionD2")?,
    ];
    let mut group_facts = Vec::new();
    project(thm, groups.len(), &rules, &mut group_facts)?;
    let mut facts = Vec::new();
    for (group, (_, count)) in group_facts.into_iter().zip(groups) {
        project(group, *count, &rules, &mut facts)?;
    }
    Ok(facts)
}
