//! Closed forms of Isabelle's ML tactic primitives used by Method.parse_tactic.

use super::*;
use crate::pure::tactic::{distinct_subgoals_tac, eq_assume_tac};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Primitive {
    All,
    None,
    Distinct,
    FlexFlex,
    Assume(i32),
    EqAssume(i32),
    Resolve {
        operation: RuleMode,
        rule: Rules,
        index: i32,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rules {
    Chained,
    Named { name: String, single: bool },
}

impl Primitive {
    pub(super) fn read(source: &str) -> Res<Self> {
        let words = source.split_ascii_whitespace().collect::<Vec<_>>();
        let unsupported = || Error::Unsupported("an Isabelle ML tactic expression".into());
        let index = |word: &str| {
            word.bytes()
                .all(|c| c.is_ascii_digit())
                .then(|| word.parse().ok())
                .flatten()
                .ok_or_else(unsupported)
        };
        match words.as_slice() {
            [] => Err(error_exn("Empty ML tactic expression")),
            ["all_tac"] => Ok(Self::All),
            ["no_tac"] => Ok(Self::None),
            ["distinct_subgoals_tac"] => Ok(Self::Distinct),
            ["flexflex_tac", "@{context}"] => Ok(Self::FlexFlex),
            ["assume_tac", "@{context}", i] => Ok(Self::Assume(index(i)?)),
            ["eq_assume_tac", i] => Ok(Self::EqAssume(index(i)?)),
            [op, "@{context}", rule @ .., i] => {
                let operation = match *op {
                    "resolve_tac" => RuleMode::Resolve,
                    "eresolve_tac" => RuleMode::Eliminate,
                    "dresolve_tac" => RuleMode::Destroy,
                    "forward_tac" => RuleMode::Forward,
                    _ => return Err(unsupported()),
                };
                let rule = match rule {
                    ["facts"] => Rules::Chained,
                    [start, end] => {
                        let (name, single) = match *start {
                            "@{thms" => (end.strip_suffix('}'), false),
                            "[@{thm" => (end.strip_suffix("}]"), true),
                            _ => return Err(unsupported()),
                        };
                        let name = name
                            .filter(|s| {
                                !s.is_empty()
                                    && s.split('.').all(|part| {
                                        part.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
                                            && part.bytes().all(|c| {
                                                c.is_ascii_alphanumeric()
                                                    || matches!(c, b'_' | b'\'')
                                            })
                                    })
                            })
                            .ok_or_else(unsupported)?;
                        Rules::Named {
                            name: name.into(),
                            single,
                        }
                    }
                    _ => return Err(unsupported()),
                };
                Ok(Self::Resolve {
                    operation,
                    rule,
                    index: index(i)?,
                })
            }
            _ => Err(unsupported()),
        }
    }

    pub(super) fn apply(&self, context: &ProofContext, facts: &[Thm]) -> Res<Tactic> {
        Ok(match self {
            Self::All => all_tac(),
            Self::None => no_tac(),
            Self::Distinct => distinct_subgoals_tac(),
            Self::FlexFlex => flexflex_tac(),
            Self::Assume(i) => assume_tac()(*i),
            Self::EqAssume(i) => eq_assume_tac()(*i),
            Self::Resolve {
                operation,
                rule,
                index,
            } => {
                let named;
                let rules = match rule {
                    Rules::Chained => facts,
                    Rules::Named { name, single } => {
                        named = (context.get_fact)(name)?;
                        if *single && named.len() != 1 {
                            return Err(error_exn("Expected a single theorem"));
                        }
                        &named
                    }
                };
                resolve_rule(*operation, rules)?(*index)
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use prove_decide::{Limits, Verdict};

    #[test]
    fn applies_the_ml_primitives_to_the_expected_goal_state() {
        for (statement, verdict) in [
            (
                r#"fixes p shows "p ==> p" by (tactic all_tac)"#,
                Verdict::Unsat,
            ),
            (
                r#"fixes p shows "p ==> p" by (raw_tactic no_tac)"#,
                Verdict::Unknown,
            ),
            (
                r#"fixes p shows "p ==> p" by (raw_tactic \<open>assume_tac @{context} 1\<close>)"#,
                Verdict::Unsat,
            ),
            (
                r#"fixes p assumes h: p shows p using h by (tactic "resolve_tac @{context} facts 1")"#,
                Verdict::Unsat,
            ),
            (
                r#"fixes p assumes h: p shows p using h by (raw_tactic "all_tac")"#,
                Verdict::Unknown,
            ),
            (
                r#"fixes p shows "p ==> p" by (tactic "eq_assume_tac 2")"#,
                Verdict::Unknown,
            ),
            (
                r#"shows "TRUE" and "TRUE" by (raw_tactic "resolve_tac @{context} @{thms Pure.conjunctionI} 1", auto)"#,
                Verdict::Unsat,
            ),
            (
                r#"shows "TRUE" and "TRUE" by (tactic "resolve_tac @{context} @{thms Pure.conjunctionI} 1", auto)"#,
                Verdict::Unknown,
            ),
            (
                r#"fixes x shows "x=x" by (tactic "resolve_tac @{context} [@{thm refl}] 1")"#,
                Verdict::Unsat,
            ),
            (
                r#"fixes x shows "x=x" by (tactic "resolve_tac @{context} @{thms noSuch} 1")"#,
                Verdict::Unknown,
            ),
        ] {
            let theory =
                format!("theory Primitives imports Constant Zenon begin lemma {statement} end");
            let result = crate::decide(&theory, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(result.verdict, verdict, "{statement}");
        }
    }
}
