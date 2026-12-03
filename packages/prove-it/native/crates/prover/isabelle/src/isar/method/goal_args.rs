//! Goal-addressed methods from Pure/Isar/args.ML, method.ML and Pure/Tools/rule_insts.ML.

use super::*;
use crate::pure::drule::cut_rl;
use crate::pure::logic::{list_implies, mk_implies, strip_params};
use crate::pure::tactical::{every, primitive};
use crate::pure::term::{TermNode, mk_abs, mk_app};
use crate::pure::thm::{
    ComposeFlags, ComposeRule, bicompose, concl_of, incr_indexes_thm, prem_of, prems_of,
    renamed_prop,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GoalSpec {
    One(i32),
    Range(i32, Option<i32>),
}

impl GoalSpec {
    fn apply(&self, tac: GoalTactic) -> Tactic {
        match *self {
            Self::One(i) => tac(i),
            Self::Range(first, last) => Rc::new(move |state: Thm| {
                let last = last.unwrap_or(nprems(&state) as i32);
                let mut results = single_seq(state);
                for i in (first..=last).rev() {
                    let Some((head, tail)) = results.pull()? else {
                        return Ok(crate::pure::seq::empty_seq());
                    };
                    let step = tac(i);
                    results = maps_seq(
                        move |state| step(state),
                        crate::pure::seq::cons_seq(head, tail),
                    );
                }
                Ok(results)
            }),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GoalAction {
    Rotate(i32),
    Rename(Vec<Name>),
    Rule {
        mode: Option<RuleMode>,
        rules: Vec<FactRef>,
        insts: Vec<OuterToken>,
    },
    Thin(Vec<OuterToken>),
    Subgoal(Vec<Vec<OuterToken>>),
}

fn rename(goal: &Term, names: &[Name]) -> Term {
    if let Some((f, b)) = goal.dest_app() {
        if let Some((imp, a)) = f.dest_app()
            && imp.is_const_named("Pure.imp")
        {
            return mk_implies(a.clone(), rename(b, names));
        }
        if let Some((name, rest)) = names.split_first()
            && f.is_const_named("Pure.all")
            && let TermNode::Abs { ty, body, .. } = &**b
        {
            return mk_app(
                f.clone(),
                mk_abs(name.clone(), ty.clone(), rename(body, rest)),
            );
        }
    }
    goal.clone()
}

fn rename_tac(names: Vec<Name>) -> GoalTactic {
    Rc::new(move |i| {
        let names = names.clone();
        primitive(move |state| {
            let goal = prem_of(&state, i)?;
            let params = strip_params(&goal);
            let short = params
                .len()
                .checked_sub(names.len())
                .ok_or_else(|| error_exn("More names than parameters in subgoal!"))?;
            let free_names = add_free_names(&goal, Vec::new());
            if names
                .iter()
                .enumerate()
                .any(|(j, name)| names[..j].contains(name) || free_names.contains(name))
            {
                return Ok(state);
            }
            let prefix: Vec<_> = params[..short]
                .iter()
                .map(|param| param.name.clone())
                .collect();
            let mut renamed = variant_list(&names, &prefix);
            renamed.extend_from_slice(&names);
            let mut prems = prems_of(&state);
            prems[i as usize - 1] = rename(&goal, &renamed);
            renamed_prop(list_implies(&prems, concl_of(&state).clone()), &state)
        })
    })
}

fn cut_rules(rules: Vec<Thm>) -> GoalTactic {
    Rc::new(move |i| {
        every(
            rules
                .iter()
                .map(|r| {
                    then_tac(
                        resolve_tac(&[cut_rl()])(i),
                        resolve_tac(std::slice::from_ref(r))(i + 1),
                    )
                })
                .collect(),
        )
    })
}

pub(super) fn tactic(
    context: &Rc<ProofContext>,
    spec: &GoalSpec,
    action: &GoalAction,
    facts: &[Thm],
) -> Res<Tactic> {
    let tac = match action {
        GoalAction::Rotate(n) => crate::pure::tactic::rotate_tac(*n),
        GoalAction::Rename(names) => rename_tac(names.clone()),
        GoalAction::Rule { mode, rules, insts } => {
            let rules = get_facts(context, rules)?;
            if insts.is_empty() {
                match mode {
                    Some(mode) => resolve_rule(*mode, &rules)?,
                    None => cut_rules(rules),
                }
            } else {
                let [rule] = &*rules else {
                    return Err(error_exn("Cannot have instantiations with multiple rules"));
                };
                dynamic(context.clone(), *mode, rule.clone(), insts.clone())
            }
        }
        GoalAction::Thin(insts) => dynamic(
            context.clone(),
            Some(RuleMode::Eliminate),
            crate::pure::drule::thin_rl(),
            insts.clone(),
        ),
        GoalAction::Subgoal(props) => {
            let tacs: Vec<_> = props
                .iter()
                .map(|insts| {
                    dynamic(
                        context.clone(),
                        Some(RuleMode::Resolve),
                        cut_rl(),
                        insts.clone(),
                    )
                })
                .collect();
            Rc::new(move |i| {
                every(
                    tacs.iter()
                        .map(|tac| crate::pure::tactical::determ(tac(i)))
                        .collect(),
                )
            })
        }
    };
    let facts = facts.to_vec();
    Ok(spec.apply(Rc::new(move |i| {
        let tac = tac.clone();
        let facts = facts.clone();
        Rc::new(move |st| then_tac(insert_tac(&facts, i)?, tac(i))(st))
    })))
}

fn named(variable: &str, prop: &str) -> Vec<OuterToken> {
    [
        (OuterTokenKind::Word, variable),
        (OuterTokenKind::Symbol, "="),
        (OuterTokenKind::String, prop),
    ]
    .map(|(kind, text)| OuterToken {
        kind,
        text: text.into(),
    })
    .into()
}

fn elim_preserve(rule: &Thm) -> Res<Thm> {
    let cut = incr_indexes_thm(rule.maxidx + 1, &crate::pure::drule::revcut_rl())?;
    let results = bicompose(
        ComposeFlags {
            flatten: true,
            is_match: false,
            incremented: false,
        },
        ComposeRule {
            is_elim: false,
            rule: rule.clone(),
            subgoals: nprems(rule),
        },
        1,
        &cut,
    )?;
    let (rules, _) = crate::pure::seq::chop_seq(2, &results)?;
    match &rules[..] {
        [rule] => Ok(rule.clone()),
        _ => Err(crate::error::thm_exn("make_elim_preserve")),
    }
}

fn dynamic(
    context: Rc<ProofContext>,
    mode: Option<RuleMode>,
    rule: Thm,
    insts: Vec<OuterToken>,
) -> GoalTactic {
    subgoal(move |goal, i| {
        let context = context.clone();
        let rule = rule.clone();
        let insts = insts.clone();
        let goal = goal.clone();
        Ok(Rc::new(move |state: Thm| {
            let rule = match mode {
                Some(RuleMode::Resolve | RuleMode::Eliminate) => rule.clone(),
                _ => elim_preserve(&rule)?,
            };
            let count = nprems(&rule);
            let rule = super::super::attributes::instantiate_goal_rule(
                &context,
                &rule,
                &insts,
                &goal,
                state.maxidx,
            )?;
            let elim = matches!(mode, Some(RuleMode::Eliminate | RuleMode::Destroy));
            let resolve = crate::pure::tactic::compose_tac(elim, rule, count)(i);
            let resolve = if mode == Some(RuleMode::Forward) {
                then_tac(resolve, assume_tac()(i))
            } else {
                resolve
            };
            resolve(state)
        }))
    })
}

impl MethodParser<'_> {
    fn goal_spec(&mut self, has_args: bool) -> Res<GoalSpec> {
        if !has_args || !self.is_symbol("[", 0) {
            return Ok(GoalSpec::One(1));
        }
        self.position += 1;
        let spec = if self.is_symbol("!", 0) {
            self.position += 1;
            GoalSpec::Range(1, None)
        } else {
            let first = self.natural()?;
            if self.is_symbol("-", 0) {
                self.position += 1;
                let end = if self.is_symbol("]", 0) {
                    None
                } else {
                    Some(self.natural()?)
                };
                GoalSpec::Range(first, end)
            } else {
                GoalSpec::One(first)
            }
        };
        self.expect_symbol("]")?;
        Ok(spec)
    }

    pub(super) fn goal_method(&mut self, name: &str, has_args: bool) -> Res<MethodText> {
        let spec = self.goal_spec(has_args)?;
        let action = match name {
            "rotate_tac" => {
                let signed = has_args && self.is_symbol("-", 0);
                self.position += usize::from(signed);
                let n = if signed
                    || has_args
                        && self
                            .peek()
                            .is_some_and(|t| t.text.starts_with(|c: char| c.is_ascii_digit()))
                {
                    self.natural()?
                } else {
                    1
                };
                GoalAction::Rotate(if signed { -n } else { n })
            }
            "thin_tac" | "rename_tac" | "subgoal_tac" => {
                let mut args = Vec::new();
                while has_args
                    && self
                        .peek()
                        .is_some_and(|t| t.kind != OuterTokenKind::Symbol)
                {
                    let t = &self.tokens[self.position];
                    if t.kind == OuterTokenKind::Word && t.text == "for" {
                        break;
                    }
                    args.push(t.text.clone());
                    self.position += 1;
                    if name == "thin_tac" {
                        break;
                    }
                }
                if args.is_empty() {
                    return Err(syntax_error(self.peek()));
                }
                let start = self.position;
                if name != "rename_tac" {
                    self.position = super::super::attributes::fixes_end(self.tokens, start)?;
                }
                let insts = |var, prop| {
                    let mut insts = named(var, prop);
                    insts.extend_from_slice(&self.tokens[start..self.position]);
                    insts
                };
                match name {
                    "thin_tac" => GoalAction::Thin(insts("V", &args[0])),
                    "rename_tac" => {
                        for n in &args {
                            if !n.starts_with(char::is_alphabetic)
                                || !n
                                    .chars()
                                    .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
                            {
                                return Err(error_exn(format!("Not an identifier: {n}")));
                            }
                        }
                        GoalAction::Rename(args.into_iter().map(Into::into).collect())
                    }
                    _ => GoalAction::Subgoal(args.iter().map(|p| insts("psi", p)).collect()),
                }
            }
            _ => {
                let mode = match name {
                    "rule_tac" => Some(RuleMode::Resolve),
                    "drule_tac" => Some(RuleMode::Destroy),
                    "frule_tac" => Some(RuleMode::Forward),
                    "erule_tac" => Some(RuleMode::Eliminate),
                    _ => None,
                };
                let mut insts = Vec::new();
                if has_args && self.is_symbol("=", 1) {
                    let start = self.position;
                    self.position =
                        super::super::attributes::named_insts_end(self.tokens, self.position)?;
                    insts = self.tokens[start..self.position].to_vec();
                    if self.word()? != "in" {
                        return Err(syntax_error(self.peek()));
                    }
                }
                let rules = if has_args {
                    self.facts(None)?
                } else {
                    Vec::new()
                };
                GoalAction::Rule { mode, rules, insts }
            }
        };
        Ok(MethodText::GoalMethod { spec, action })
    }
}
