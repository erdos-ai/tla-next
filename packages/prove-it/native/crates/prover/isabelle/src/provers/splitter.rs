//! Case splitting after Isabelle2025's Provers/splitter.ML.
//! Copyright (c) 1995 Technische Universitaet Muenchen, see LICENSE.

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{Res, error_exn};
use crate::provers::classical::{ClassicalContext, safe_tac};
use crate::pure::drule::{gen_all, reflexive_thm};
use crate::pure::envir::aeconv;
use crate::pure::goal::select_goal;
use crate::pure::interrupt::{check_interrupt, check_stack};
use crate::pure::logic::{
    Binder, all_const, dest_equals, mk_equals, rlist_abs, strip_assums_concl, strip_assums_hyp,
    strip_params,
};
use crate::pure::raw_simplifier::{LoopTac, Simpset};
use crate::pure::seq::empty_seq;
use crate::pure::tactic::{compose_tac, dresolve_tac, eresolve_tac, resolve_tac, rotate_tac};
use crate::pure::tactical::{
    GoalTactic, Tactic, all_tac, determ, every, first_goal, no_tac, repeat1, subgoal, then_all_new,
    then_tac, try_tac,
};
use crate::pure::term::{
    Name, Term, TermNode, Typ, TypNode, abstract_over, empty_sort, eq_typ, exists_subterm,
    fastype_of, fastype_of1, fun_t, head_of, incr_boundvars, list_comb, loose_bnos, mk_abs, mk_app,
    mk_bound, mk_free, mk_tfree, mk_var, strip_comb,
};
use crate::pure::thm::{
    Instantiation, Thm, abstract_rule, assume, combination, concl_of, forall_elim,
    generalize_types_and_terms, implies_intr, instantiate, instantiate_types, lift_rule, nprems,
    prem_of, reflexive, rs, transitive,
};
use crate::pure::types::{TyEnv, empty_ty_env, match_types, subst_type};
use crate::tla::classical_setup::get_fact;
use crate::tla::logic::load_logic;
use crate::tla::simpdata::split_equation;

fn fact(name: &str) -> Res<Thm> {
    get_fact(&load_logic(), &format!("PredicateLogic.{name}"))
}

#[derive(Clone)]
struct Rule {
    eq: Thm,
    pattern: Term,
    result: Typ,
    constant: Name,
    arg_count: usize,
    asm: bool,
}

impl Rule {
    fn name(&self) -> Name {
        let asm = if self.asm { "asm " } else { "" };
        let ty = type_name(head_of(&self.pattern).ty().expect("a Const"));
        format!("split {asm}{} :: {ty}", self.constant).into()
    }

    fn new(thm: &Thm) -> Res<Self> {
        let eq = split_equation(&gen_all(thm)?)?;
        let wrong = || error_exn("Wrong format for split rule");
        let (lhs, rhs) = dest_equals(concl_of(&eq)).map_err(|_| wrong())?;
        let (_, arg) = lhs
            .dest_app()
            .filter(|(p, _)| p.is_var())
            .ok_or_else(wrong)?;
        let (head, args) = strip_comb(arg);
        let TermNode::Const { name, .. } = &*head else {
            return Err(wrong());
        };
        let asm = rhs
            .dest_app()
            .is_some_and(|(head, _)| head.is_const_named("PredicateLogic.not"));
        Ok(Self {
            pattern: arg.clone(),
            result: fastype_of(&lhs)?,
            constant: name.clone(),
            arg_count: args.len(),
            eq,
            asm,
        })
    }
}

fn fo_match(types: &[Typ], p: &Term, t: &Term, env: &TyEnv) -> Res<Option<TyEnv>> {
    let _depth = check_stack()?;
    match (&**p, &**t) {
        (TermNode::Var { ty, .. }, _) => match_types(ty, &fastype_of1(types, t)?, env),
        (
            TermNode::Const { name, ty },
            TermNode::Const {
                name: other,
                ty: oty,
            },
        )
        | (
            TermNode::Free { name, ty },
            TermNode::Free {
                name: other,
                ty: oty,
            },
        ) if name == other => match_types(ty, oty, env),
        (TermNode::Bound { index }, TermNode::Bound { index: i }) if index == i => {
            Ok(Some(env.clone()))
        }
        (
            TermNode::Abs { ty, body, .. },
            TermNode::Abs {
                ty: uty, body: u, ..
            },
        ) => {
            let Some(env) = match_types(ty, uty, env)? else {
                return Ok(None);
            };
            fo_match(&[std::slice::from_ref(uty), types].concat(), body, u, &env)
        }
        (TermNode::App { fun, arg, .. }, TermNode::App { fun: g, arg: x, .. }) => {
            let Some(env) = fo_match(types, fun, g, env)? else {
                return Ok(None);
            };
            fo_match(types, arg, x, &env)
        }
        _ => Ok(None),
    }
}

struct Site {
    lifts: usize,
    depth: usize,
    predicate: Term,
}

fn abstract_occurrences(redex: &Term, body: &Term, depth: i32) -> Res<Term> {
    let _stack = check_stack()?;
    if aeconv(&incr_boundvars(depth, redex), body) {
        return Ok(mk_bound(depth));
    }
    Ok(match &**body {
        TermNode::Abs { name, ty, body, .. } => mk_abs(
            name.clone(),
            ty.clone(),
            abstract_occurrences(redex, body, depth + 1)?,
        ),
        TermNode::App { fun, arg, .. } => mk_app(
            abstract_occurrences(redex, fun, depth)?,
            abstract_occurrences(redex, arg, depth)?,
        ),
        TermNode::Bound { index } if *index >= depth => mk_bound(index + 1),
        _ => body.clone(),
    })
}

struct Search<'a> {
    rule: &'a Rule,
    root: &'a Term,
    ty: Typ,
    best: Option<Site>,
}

impl Search<'_> {
    fn sites(
        &mut self,
        term: &Term,
        types: &[Typ],
        path: &mut Vec<usize>,
        abs: &mut Vec<(Typ, usize)>,
    ) -> Res<()> {
        let _stack = check_stack()?;
        check_interrupt()?;
        if let TermNode::Abs { ty, body, .. } = &**term {
            let types = [std::slice::from_ref(ty), types].concat();
            abs.push((fastype_of1(&types, body)?, path.len()));
            path.push(0);
            self.sites(body, &types, path, abs)?;
            path.pop();
            abs.pop();
            return Ok(());
        }
        let (head, args) = strip_comb(term);
        for (index, arg) in args.iter().enumerate().rev() {
            path.push(index);
            self.sites(arg, types, path, abs)?;
            path.pop();
        }
        if !head.is_const_named(&self.rule.constant) || args.len() < self.rule.arg_count {
            return Ok(());
        }
        let redex = list_comb(head, &args[..self.rule.arg_count]);
        if fo_match(types, &self.rule.pattern, &redex, &empty_ty_env())?.is_none() {
            return Ok(());
        }
        let bound = loose_bnos(&redex)
            .into_iter()
            .filter(|&i| i >= 0 && (i as usize) < abs.len())
            .min();
        let root_ty = bound.map_or(&self.ty, |i| &abs[abs.len() - 1 - i as usize].0);
        if !eq_typ(&self.rule.result, root_ty) {
            return Ok(());
        }
        let lifts = if bound.is_some() { abs.len() } else { 0 };
        if self
            .best
            .as_ref()
            .is_some_and(|s| (s.lifts, s.depth) <= (lifts, path.len()))
        {
            return Ok(());
        }
        let predicate = if lifts == 0 {
            let ty = fastype_of1(types, &redex)?;
            let closed = incr_boundvars(-(abs.len() as i32), &redex);
            mk_abs("", ty, abstract_occurrences(&closed, self.root, 0)?)
        } else {
            let path = &path[..abs[0].1];
            let (context, ty) = abstract_position(self.root, path, &types[abs.len()..])?;
            mk_abs("", ty, context)
        };
        self.best = Some(Site {
            lifts,
            depth: path.len(),
            predicate,
        });
        Ok(())
    }
}

fn abstract_position(term: &Term, path: &[usize], types: &[Typ]) -> Res<(Term, Typ)> {
    let Some((&index, rest)) = path.split_first() else {
        return Ok((mk_bound(0), fastype_of1(types, term)?));
    };
    let (head, mut args) = strip_comb(term);
    let (context, ty) = abstract_position(&args[index], rest, types)?;
    for (i, arg) in args.iter_mut().enumerate() {
        *arg = if i == index {
            context.clone()
        } else {
            incr_boundvars(1, arg)
        };
    }
    Ok((list_comb(incr_boundvars(1, &head), &args), ty))
}

fn lift_theorem() -> Res<Thm> {
    let ty = |n| mk_tfree(n, empty_sort());
    let (a, b, c) = (ty("'a"), ty("'b"), ty("'c"));
    let fty = fun_t(a.clone(), b);
    let (q, r) = (mk_free("Q", fty.clone()), mk_free("R", fty.clone()));
    let (p, d) = (mk_free("P", fun_t(fty, c.clone())), mk_free("C", c));
    let x = mk_free("x", a.clone());
    let point = mk_equals(mk_app(q, x.clone()), mk_app(r, x.clone()))?;
    let all = mk_app(
        all_const(a.clone()),
        mk_abs("x", a, abstract_over(&x, &point)),
    );
    let eq = abstract_rule("x", &x, &forall_elim(&x, &assume(all.clone())?)?)?;
    let eq = combination(&reflexive(&p)?, &eq)?;
    let next = mk_equals(dest_equals(&eq.prop)?.1, d)?;
    let th = implies_intr(
        &all,
        &implies_intr(&next, &transitive(&eq, &assume(next.clone())?)?)?,
    )?;
    generalize_types_and_terms(
        &["'a".into(), "'b".into(), "'c".into()],
        &["P".into(), "Q".into(), "R".into(), "C".into()],
        0,
        &th,
    )
}

fn instantiate_predicate(
    rule: &Thm,
    goal: &Term,
    maxidx: i32,
    params: &[Binder],
    context: Term,
) -> Res<Thm> {
    let rule = lift_rule(goal, maxidx, rule);
    let lhs = dest_equals(strip_assums_concl(&rule.prop))?.0;
    let pred = head_of(&lhs);
    let term = rlist_abs(params, context);
    let ty = pred.ty().ok_or_else(|| error_exn("Bad split predicate"))?;
    let types = match_types(ty, &fastype_of(&term)?, &empty_ty_env())?
        .ok_or_else(|| error_exn("Bad type for split predicate"))?;
    let var = mk_var(
        pred.name().expect("a Var").clone(),
        pred.index().expect("a Var"),
        subst_type(&types, ty),
    );
    instantiate(
        &[Instantiation {
            variable: var,
            term,
        }],
        &instantiate_types(&types, &rule),
    )
}

fn lift_split(rule: Rc<Rule>, index: i32) -> Tactic {
    Rc::new(move |state| {
        let goal = prem_of(&state, index)?;
        let (root, _) = dest_equals(strip_assums_concl(&goal))?;
        let params: Vec<_> = strip_params(&goal).into_iter().rev().collect();
        let types: Vec<_> = params.iter().map(|p| p.ty.clone()).collect();
        let mut search = Search {
            rule: &rule,
            root: &root,
            ty: fastype_of1(&types, &root)?,
            best: None,
        };
        search.sites(&root, &types, &mut Vec::new(), &mut Vec::new())?;
        let Some(site) = search.best else {
            return Ok(empty_seq());
        };
        let lifting = site.lifts != 0;
        let step = if lifting {
            lift_theorem()?
        } else {
            rule.eq.clone()
        };
        let step = instantiate_predicate(&step, &goal, state.maxidx, &params, site.predicate)?;
        if lifting {
            every(vec![
                compose_tac(false, step, 2)(index),
                resolve_tac(&[reflexive_thm()])(index + 1),
                lift_split(rule.clone(), index),
            ])(state)
        } else {
            compose_tac(false, step, 0)(index)(state)
        }
    })
}

fn split(rule: Rc<Rule>) -> Res<GoalTactic> {
    let first = resolve_tac(&[rs(&fact("meta_eq_to_iff")?, &fact("iffD2")?)?]);
    Ok(Rc::new(move |i| {
        then_tac(first(i), lift_split(rule.clone(), i))
    }))
}

fn flat_prems(i: i32) -> Res<Tactic> {
    let disj = eresolve_tac(&[fact("disjE")?]);
    let conj = eresolve_tac(&[fact("conjE")?, fact("exE")?]);
    let not = dresolve_tac(&[fact("notnotD")?])?;
    Ok(subgoal(move |t, i| {
        let hyps = strip_assums_hyp(t);
        let disjunction = hyps
            .first()
            .and_then(Term::dest_app)
            .is_some_and(|(head, arg)| {
                head.is_const_named("PredicateLogic.Trueprop")
                    && head_of(arg).is_const_named("PredicateLogic.disj")
            });
        let start = if disjunction {
            every(vec![
                disj(i),
                rotate_tac(-1)(i),
                rotate_tac(-1)(i + 1),
                flat_prems(i + 1)?,
            ])
        } else {
            all_tac()
        };
        Ok(every(vec![
            start,
            try_tac(repeat1(conj(i))),
            try_tac(repeat1(not(i))),
        ]))
    })(i))
}

fn rule_tactic(rule: Rc<Rule>) -> Res<GoalTactic> {
    // Splitter composes the equation with zero premises, so a conditional rule cannot resolve.
    if nprems(&rule.eq) != 0 {
        return Ok(Rc::new(|_| no_tac()));
    }
    let split = split(rule.clone())?;
    if !rule.asm {
        return Ok(split);
    }
    let start = eresolve_tac(&[fact("contrapos2")?]);
    let finish = eresolve_tac(&[fact("contrapos")?]);
    Ok(subgoal(move |goal, i| {
        let Some(n) = strip_assums_hyp(goal)
            .iter()
            .position(|t| exists_subterm(&mut |x| x.is_const_named(&rule.constant), t))
        else {
            return Ok(no_tac());
        };
        Ok(determ(every(vec![
            rotate_tac(n as i32)(i),
            start(i),
            split(i),
            rotate_tac(-1)(i),
            finish(i),
            rotate_tac(-1)(i),
            flat_prems(i)?,
        ])))
    }))
}

pub(crate) fn method(rules: &[Thm]) -> Res<GoalTactic> {
    Ok(first_goal(
        rules
            .iter()
            .map(|r| rule_tactic(Rc::new(Rule::new(r)?)))
            .collect::<Res<_>>()?,
    ))
}

fn type_name(ty: &Typ) -> String {
    match &**ty {
        TypNode::Type { name, args, .. } if args.is_empty() => name.to_string(),
        TypNode::Type { name, args, .. } => format!(
            "({}){name}",
            args.iter().map(type_name).collect::<Vec<_>>().join(", ")
        ),
        _ => "_".to_owned(),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Declaration {
    Add,
    Safe,
    Delete,
}

pub(crate) fn default_loop(thm: &Thm) -> Res<LoopTac> {
    let rule = Rc::new(Rule::new(thm)?);
    let name = rule.name();
    let tactic = rule_tactic(rule)?;
    Ok(LoopTac {
        name,
        tactic: Rc::new(move |_| tactic.clone()),
    })
}

pub(crate) fn modify(
    ss: &mut Simpset,
    classical: Rc<RefCell<ClassicalContext>>,
    fact: &Thm,
    kind: Declaration,
) -> Res<()> {
    let rule = Rc::new(Rule::new(fact)?);
    let name = rule.name();
    let mut loops = ss.loop_tacs.to_vec();
    let index = loops.iter().position(|l| l.name == name);
    if kind == Declaration::Delete {
        if let Some(i) = index {
            loops.remove(i);
        }
    } else {
        let tactic = rule_tactic(rule.clone())?;
        let safe_split = !rule.asm && kind == Declaration::Safe;
        let entry = LoopTac {
            name,
            tactic: Rc::new(move |_| {
                if safe_split {
                    let safe = select_goal(safe_tac(&classical.borrow()));
                    then_all_new(tactic.clone(), Rc::new(move |i| try_tac(safe(i))))
                } else {
                    tactic.clone()
                }
            }),
        };
        match index {
            Some(i) => loops[i] = entry,
            None => loops.insert(0, entry),
        }
    }
    ss.loop_tacs = loops.into();
    Ok(())
}

#[cfg(test)]
mod tests {
    use prove_decide::{Limits, Verdict};

    #[test]
    fn split_rules_and_simplifier_modifiers() {
        let rule = r#"assumes h: "\<And>Q p t. Q(cond(p,t,t)) = Q(t)""#;
        let asm = r#"assumes h: "\<And>Q p t. Q(cond(p,t,t)) = (\<not>(p \<and> \<not>Q(t) \<or> \<not>p \<and> \<not>Q(t)))""#;
        for (assumes, proof, proved) in [
            (
                rule,
                r#"shows "(cond(a,b,b)) = b" by (split h, rule refl)"#,
                true,
            ),
            (rule, r#"shows "b=b" by (split h, rule refl)"#, false),
            (
                rule,
                r#"shows "(cond(a,b,b)) = (cond(a,b,b))" by (split h, rule refl)"#,
                true,
            ),
            (
                "",
                r#"shows "(cond(a,b,b)) = b" by (split splitCond, rule refl)"#,
                false,
            ),
            ("", r#"shows "a=a" by (split refl)"#, false),
            (
                rule,
                r#"shows "\<forall>x : (cond(a,x,x)) = x" by (split h, rule allI, rule refl)"#,
                true,
            ),
            (
                rule,
                r#"shows "\<forall>x : (cond(a,b,b)) = b" by (split h, rule allI, rule refl)"#,
                true,
            ),
            (
                rule,
                r#"shows "\<And>x. (cond(a,x,x)) = x" by (split h, rule refl)"#,
                true,
            ),
            (
                asm,
                r#"shows "(cond(a,b,b)) ==> b" by (split h, assumption+)"#,
                true,
            ),
            (
                rule,
                r#"shows "(cond(a,b,b)) = b" by (simp only: split: h)"#,
                true,
            ),
            (
                rule,
                r#"shows "(cond(a,b,b)) = b" by (simp only: split: h split del: h)"#,
                false,
            ),
            (
                rule,
                r#"shows "(cond(a,b,b)) = b" by (simp only: split!: h)"#,
                true,
            ),
            (
                rule,
                r#"shows "(cond(a,b,b)) = b" by (auto simp only: split: h)"#,
                true,
            ),
            (
                rule,
                r#"shows "(cond(a,b,b)) = b" by (simp only: split add: h)"#,
                false,
            ),
            (
                rule,
                r#"shows "(cond(a,b,c)) = b" by (split h, rule refl)"#,
                false,
            ),
        ] {
            let text = format!(
                "theory Split imports Constant Zenon begin lemma t: fixes a b c {assumes} {proof} end"
            );
            let decision = crate::decide(&text, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(
                decision.verdict == Verdict::Unsat,
                proved,
                "{proof}: {decision:?}"
            );
        }
    }
}
