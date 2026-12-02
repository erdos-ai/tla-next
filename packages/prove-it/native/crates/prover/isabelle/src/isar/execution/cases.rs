//! Local case contexts from Pure/Isar/rule_cases.ML, proof_context.ML and proof.ML.

use super::*;
use crate::isar::induct::{CaseRule, Kind, default_case_rule, select_case_rule};
use crate::isar::method::{MethodText, resolve_fact};
use crate::pure::logic::{strip_assums_hyp, strip_params};
use crate::pure::term::{add_vars, maxidx_of_typ, mk_free, subst_bounds};
use crate::pure::thm::prems_of;

impl Context {
    pub(super) fn method_cases(
        &self,
        context: &ProofContext,
        initial: Option<&MethodText>,
        facts: &[Thm],
    ) -> Res<Vec<(String, Term)>> {
        let explicit;
        let (term, rule) = match initial {
            Some(MethodText::Induct {
                kind: Kind::Cases,
                term,
            }) => match select_case_rule(facts)? {
                CaseRule::Custom(rule) => (term, Some(rule)),
                CaseRule::Registered => return Ok(Vec::new()),
                CaseRule::Default => (term, None),
            },
            Some(MethodText::InductRule {
                kind: Kind::Cases,
                term,
                rule,
            }) => {
                explicit = resolve_fact(context, rule)?;
                (term, explicit.first())
            }
            _ => return Ok(Vec::new()),
        };
        let (rule, names) = if let Some(rule) = rule
            && let Some((_, names)) = self
                .considered
                .iter()
                .rev()
                .find(|(r, _)| Thm::ptr_eq(r, rule))
            && term.is_none()
        {
            (rule.clone(), names.clone())
        } else {
            let default = crate::tla::classical_setup::get_fact(
                &crate::tla::logic::load_logic(),
                "PredicateLogic.case_split",
            )?;
            if rule.is_some_and(|r| !Thm::ptr_eq(r, &default)) {
                return Ok(Vec::new());
            }
            (
                default_case_rule(context, term.as_deref())?,
                vec!["True".into(), "False".into()],
            )
        };
        Ok(names.into_iter().zip(prems_of(&rule)).collect())
    }

    pub(super) fn open_case(
        &mut self,
        name: &str,
        binding: Option<&str>,
        parameters: &[String],
        assumptions: &mut Vec<Term>,
        exports: &mut Vec<Export>,
    ) -> Res<()> {
        let (_, premise) = self
            .cases
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .ok_or_else(|| error_exn(format!("Undefined case: {name}")))?;
        let params = strip_params(premise);
        if parameters.len() > params.len() {
            return Err(error_exn(format!("Too many parameters for case {name}")));
        }
        let mut arguments = Vec::new();
        for (index, param) in params.into_iter().enumerate() {
            if maxidx_of_typ(&param.ty, -1) >= 0 {
                return Err(error_exn(format!(
                    "Illegal schematic variable in case {name}"
                )));
            }
            let variable = parameters
                .get(index)
                .filter(|s| s.as_str() != "_")
                .map_or(param.name.as_ref(), String::as_str);
            self.binds.add_fixes(&[(variable.into(), None)])?;
            let free = mk_free(variable, param.ty);
            exports.push(Export::Fix(variable.into()));
            self.binds.declare_term(&free);
            arguments.push(free);
        }
        arguments.reverse();
        let mut facts = Vec::new();
        for hyp in strip_assums_hyp(premise) {
            if !add_vars(&hyp, Vec::new()).is_empty() {
                return Err(error_exn(format!(
                    "Illegal schematic variable in case {name}"
                )));
            }
            let prop = subst_bounds(&arguments, &hyp);
            facts.push(norm_hhf(&assume(prop.clone())?)?);
            self.binds.declare_term(&prop);
            assumptions.push(prop.clone());
            exports.push(Export::Assume(prop));
        }
        // The conclusion of case_split and consider is schematic, so check_case drops its binding.
        for variable in ["case", "this", "dddot"] {
            self.binds.binds.remove(&(variable.into(), 0));
        }
        self.note(&Some(binding.unwrap_or(name).into()), facts);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use prove_decide::{Limits, Verdict};

    #[test]
    fn enters_only_declared_cases_and_exports_their_assumptions() {
        for (lemma, verdict) in [
            (
                r#"lemma L: fixes P :: c shows "P | ~P" proof (cases P)
                  case True from True show ?thesis by (rule disjI1)
                next
                  case negative: False from negative show ?thesis by (rule disjI2)
                qed"#,
                Verdict::Unsat,
            ),
            (
                r#"lemma L: fixes P :: c shows "P | ~P" proof (cases P rule: case_split)
                    case True thus ?thesis by (rule disjI1)
                  next
                    case False thus ?thesis by (rule disjI2)
                  qed"#,
                Verdict::Unsat,
            ),
            (
                r#"lemma L: fixes P Q :: c assumes h: Q shows "P | ~P" using h proof (cases P)
                    case True from True show ?thesis by (rule disjI1)
                  next
                    case False from False show ?thesis by (rule disjI2)
                  qed"#,
                Verdict::Unsat,
            ),
            (
                r#"lemma L: fixes P :: "c => c" and Q :: c
                assumes h: "(\<exists>x: P(x)) | Q" shows "Q | (\<exists>x: P(x))" proof -
                  from h consider (found) x where "P(x)" | "Q" by blast
                  note split = this
                  from split h show ?thesis proof cases
                    case (found y) from found have "P(y)" .
                    thus ?thesis by blast
                  next
                    case 2 thus ?thesis by (rule disjI1)
                  qed
                qed"#,
                Verdict::Unsat,
            ),
            (
                r#"lemma L: fixes P :: c shows "P | ~P" proof (cases P)
                  case bogus show ?thesis by blast
                qed"#,
                Verdict::Unknown,
            ),
            (
                r#"lemma L: fixes P :: c shows "P" proof (cases P)
                  case True thus ?thesis .
                next
                  case False from True show ?thesis .
                qed"#,
                Verdict::Unknown,
            ),
            (
                r#"lemma L: fixes P :: c shows "P | ~P" proof (cases P)
                  case (True x) show ?thesis by blast
                qed"#,
                Verdict::Unknown,
            ),
            (
                r#"lemma L: fixes P Q :: c assumes h: "P | Q" shows P proof -
                  from h consider (left) P | (right) Q by blast
                  then show ?thesis proof cases
                    case left thus ?thesis .
                  next
                    case right thus ?thesis .
                  qed
                qed"#,
                Verdict::Unknown,
            ),
        ] {
            let theory = format!("theory Branch imports Constant Zenon begin {lemma} end");
            let decision = crate::decide(&theory, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(decision.verdict, verdict, "{lemma}");
        }
    }
}
