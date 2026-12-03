//! Local case contexts from Pure/Isar/rule_cases.ML, proof_context.ML and proof.ML.

use super::*;
use crate::isar::induct::{CaseRule, Kind, default_case_rule, select_case_rule};
use crate::isar::method::MethodText;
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
        let Some(MethodText::Induct(args)) = initial else {
            return Ok(Vec::new());
        };
        if args.kind != Kind::Cases {
            return Ok(Vec::new());
        }
        let explicit;
        let rule = if args.rule.is_some() {
            explicit = args.explicit_rule(context)?;
            explicit.as_ref().map(|(rule, _)| rule)
        } else {
            match select_case_rule(facts)? {
                CaseRule::Custom(rule) => Some(rule),
                CaseRule::Registered => return Ok(Vec::new()),
                CaseRule::Default => None,
            }
        };
        let (rule, names) = if let Some(rule) = rule
            && let Some((_, names)) = self
                .considered
                .iter()
                .rev()
                .find(|(r, _)| Thm::ptr_eq(r, rule))
            && args.insts.is_empty()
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
                default_case_rule(context, args)?,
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
        let mut hypotheses = Vec::new();
        for hyp in strip_assums_hyp(premise) {
            crate::isar::conjunction::dest_conjunctions(hyp, &mut hypotheses);
        }
        for hyp in hypotheses {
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
        for variable in ["case", "this", "dddot"] {
            self.binds.binds.remove(&(variable.into(), 0));
        }
        let conclusion = subst_bounds(&arguments, strip_assums_concl(premise));
        if add_vars(&conclusion, Vec::new()).is_empty() {
            self.binds.bind_statement_part("case", &conclusion, false)?;
        }
        self.note(&Some(binding.unwrap_or(name).into()), facts);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use prove_decide::{Limits, Verdict};

    #[test]
    fn goal_cases_uses_the_selected_subgoals_and_method_branch() {
        for (proof, expected) in [
            (r#"(goal_cases "") case "" thus ?case ."#, Verdict::Unknown),
            (
                r#"(goal_cases "a.b") case "a.b" thus ?case ."#,
                Verdict::Unknown,
            ),
            ("goal_cases case 1 then show ?case by this", Verdict::Unsat),
            (
                "(goal_cases named) case named then show ?case by this",
                Verdict::Unsat,
            ),
            (
                "(fail | (goal_cases named)?) case named thus ?case .",
                Verdict::Unsat,
            ),
            (
                "(goal_cases named, succeed) case named thus ?case .",
                Verdict::Unsat,
            ),
            (
                "(succeed; goal_cases named) case named thus ?case .",
                Verdict::Unsat,
            ),
            (
                "((goal_cases named)[1]) case named thus ?case .",
                Verdict::Unsat,
            ),
            (
                "(succeed | goal_cases named) case named thus ?case .",
                Verdict::Unknown,
            ),
            (
                "(goal_cases a b | goal_cases named) case named thus ?case .",
                Verdict::Unknown,
            ),
        ] {
            let theory = format!(
                "theory Branch imports Constant Zenon begin lemma fixes p shows \"p ==> p\" proof {proof} qed end"
            );
            let decision = crate::decide(&theory, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(decision.verdict, expected, "{proof}");
        }
        for lemma in [
            r#"lemma fixes p q shows "(p &&& q) ==> TRUE" proof (goal_cases b)
                case b have q using b(2) . next show TRUE by auto qed"#,
            r#"lemma "lemma": "TRUE" by simp lemma "TRUE" by (rule "lemma")
               lemma fixes p shows "p ==> p" proof (goal_cases "if") case "if"
               show ?case using "if" by this qed"#,
            r#"lemma "!!x::c. x = x" proof (goal_cases b) case (b y) show ?case by (rule refl) qed"#,
            r#"lemma fixes p shows "p ==> p & p" proof (rule conjI, goal_cases left right)
                case left thus ?case . next case right thus ?case . qed"#,
        ] {
            let theory = format!("theory Branch imports Constant Zenon begin {lemma} end");
            let decision = crate::decide(&theory, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(decision.verdict, Verdict::Unsat, "{lemma}");
        }

        for (param, verdict) in [
            ("2", Verdict::Unknown),
            ("_", Verdict::Unsat),
            (r#""_""#, Verdict::Unknown),
            (r#""y""#, Verdict::Unsat),
        ] {
            let theory = format!(
                r#"theory Params imports Constant Zenon begin lemma "!!x::c. x = x"
                proof (goal_cases b) case (b {param}) show ?case by (rule refl) qed end"#
            );
            let result = crate::decide(&theory, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(result.verdict, verdict, "{param}");
        }
    }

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
