//! The method combinators of Pure/Isar/method.ML carry the case context with each result.

use super::*;
use crate::pure::goal::{restrict, unrestrict};
use crate::pure::logic::{list_all, list_implies, strip_assums_hyp, strip_params};
use crate::pure::seq::map_seq;
use crate::pure::tactical::{first, primitive, repeat1, then_all_new_by};
use crate::pure::thm::prems_of;

type CaseState = (Thm, Vec<(String, Term)>);

fn bypass(tactic: Tactic) -> Tactic<CaseState> {
    Rc::new(move |(state, cases)| {
        Ok(map_seq(
            move |state| Ok((state, cases.clone())),
            tactic(state)?,
        ))
    })
}

fn select(tactic: Tactic<CaseState>, index: i32, count: i32) -> Tactic<CaseState> {
    then_tac(
        then_tac(
            bypass(primitive(move |state| restrict(index, count, &state))),
            tactic,
        ),
        bypass(primitive(move |state| unrestrict(index, &state))),
    )
}

fn goal_cases(names: &[String], state: Thm, mut cases: Vec<(String, Term)>) -> Res<Seq<CaseState>> {
    let premises = prems_of(&state);
    if names.len() > premises.len() {
        return Err(error_exn("Excessive case names"));
    }
    let numbered;
    let names = if names.is_empty() {
        numbered = (1..=premises.len())
            .map(|i| i.to_string())
            .collect::<Vec<_>>();
        &numbered
    } else {
        names
    };
    for (name, prem) in names.iter().zip(premises) {
        if name.is_empty() {
            continue;
        }
        let name = crate::isar::theory::checked_binding(name.clone())?;
        let mut fixes = strip_params(&prem);
        for p in &mut fixes {
            p.name = format!(":{}", p.name).into();
        }
        let body = list_implies(&strip_assums_hyp(&prem), strip_assums_concl(&prem).clone());
        cases.push((name, list_all(&fixes, body)));
    }
    Ok(single_seq((state, cases)))
}

pub(super) fn method(
    context: &Rc<ProofContext>,
    text: &MethodText,
    facts: &[Thm],
) -> Res<Tactic<CaseState>> {
    let methods = |texts: &[MethodText]| {
        texts
            .iter()
            .map(|m| method(context, m, facts))
            .collect::<Res<Vec<_>>>()
    };
    Ok(match text {
        MethodText::GoalCases(names) => {
            let names = names.clone();
            then_tac(
                bypass(super::super::conjunction::preparation()),
                Rc::new(move |(state, cases)| goal_cases(&names, state, cases)),
            )
        }
        MethodText::Then { methods: texts } => methods(texts)?
            .into_iter()
            .reduce(then_tac)
            .unwrap_or_else(all_tac),
        MethodText::OrElse { methods: texts } => first(methods(texts)?),
        MethodText::Try { method: inner } => or_else(method(context, inner, facts)?, all_tac()),
        MethodText::Repeat1 { method: inner } => repeat1(method(context, inner, facts)?),
        MethodText::SelectGoals {
            method: inner,
            count,
        } => then_tac(
            bypass(super::super::conjunction::preparation()),
            select(method(context, inner, facts)?, 1, *count),
        ),
        MethodText::ThenAllNew { methods: texts } => {
            let chain = methods(texts)?
                .into_iter()
                .map(|tactic| -> GoalTactic<CaseState> {
                    Rc::new(move |i| select(tactic.clone(), i, 1))
                })
                .reduce(|a, b| then_all_new_by(a, b, |(state, _)| nprems(state)));
            then_tac(
                bypass(super::super::conjunction::preparation()),
                chain.map_or_else(all_tac, |c| c(1)),
            )
        }
        MethodText::MlTactic { raw: true, .. }
        | MethodText::Induct(crate::isar::induct::Arguments {
            kind: crate::isar::induct::Kind::Induct,
            ..
        }) => bypass(evaluate_primitive(context, text)(facts)?),
        _ => bypass(then_tac(
            super::super::conjunction::preparation(),
            evaluate_primitive(context, text)(facts)?,
        )),
    })
}

pub(in crate::isar) fn initial_with_cases(
    context: &Rc<ProofContext>,
    text: &MethodText,
    facts: &[Thm],
    state: Thm,
) -> Res<Seq<CaseState>> {
    method(context, text, facts)?((state, Vec::new()))
}
