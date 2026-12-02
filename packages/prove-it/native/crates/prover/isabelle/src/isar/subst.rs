//! Single-occurrence substitution after Isabelle's Tools/eqsubst.ML.
//! Copyright (c) 1986-2025 University of Cambridge, Technische Universitaet Muenchen, and
//! contributors, see LICENSE.

use std::rc::Rc;

use super::method::ProofContext;
use crate::error::{Error, Res};
use crate::pure::conv::{Conversion, gconv_rule, imp_cong_rule};
use crate::pure::envir::empty_tenv;
use crate::pure::goal::select_goal;
use crate::pure::interrupt::{check_interrupt, check_stack};
use crate::pure::logic::{dest_equals, dest_implies, is_implies};
use crate::pure::name::{NameContext, declare_name, make_name_context, variant_name};
use crate::pure::pattern::{MatchEnv, is_first_order, match_pattern};
use crate::pure::raw_simplifier::SimpContext;
use crate::pure::rewriter::instantiate_match;
use crate::pure::seq::{empty_seq, maps_seq, seq_of_list, single_seq};
use crate::pure::tactical::{Tactic, all_tac, then_tac};
use crate::pure::term::{Term, TermNode, add_free_names, maxidx_of_term, mk_free, subst_bound};
use crate::pure::thm::{Thm, abstract_rule, combination, nprems, prem_of, reflexive};
use crate::pure::types::empty_ty_env;

struct Rewrite {
    equation: Thm,
    lhs: Term,
}

impl Rewrite {
    fn within(&self, term: &Term, names: &NameContext) -> Res<Vec<Thm>> {
        let _depth = check_stack()?;
        check_interrupt()?;
        let mut rewrites = Vec::new();
        if let Some((fun, arg)) = term.dest_app() {
            for eq in self.within(fun, names)? {
                rewrites.push(combination(&eq, &reflexive(arg)?)?);
            }
        }
        let env = MatchEnv {
            tyenv: empty_ty_env(),
            tenv: empty_tenv(),
        };
        if let Some(env) = match_pattern(&self.lhs, term, &env)? {
            rewrites.push(instantiate_match(&env, &self.equation)?);
        }
        match &**term {
            TermNode::App { fun, arg, .. } => {
                for eq in self.within(arg, names)? {
                    rewrites.push(combination(&reflexive(fun)?, &eq)?);
                }
            }
            TermNode::Abs { name, ty, body, .. } => {
                let (fresh, names) = variant_name(name, names);
                let free = mk_free(fresh.clone(), ty.clone());
                for eq in self.within(&subst_bound(&free, body), &declare_name(&fresh, &names))? {
                    rewrites.push(abstract_rule(name, &free, &eq)?);
                }
            }
            _ => {}
        }
        Ok(rewrites)
    }

    fn goal(&self, term: &Term, asm: bool, names: &NameContext) -> Res<Vec<Thm>> {
        let _depth = check_stack()?;
        let mut results = Vec::new();
        if let Some((all, abs)) = term.dest_app()
            && all.is_const_named("Pure.all")
            && let TermNode::Abs { name, ty, body, .. } = &**abs
        {
            let (fresh, names) = variant_name(name, names);
            let free = mk_free(fresh.clone(), ty.clone());
            for eq in self.goal(
                &subst_bound(&free, body),
                asm,
                &declare_name(&fresh, &names),
            )? {
                results.push(combination(
                    &reflexive(all)?,
                    &abstract_rule(name, &free, &eq)?,
                )?);
            }
        } else if is_implies(term) {
            let (a, b) = dest_implies(term)?;
            if asm {
                for eq in self.within(&a, names)? {
                    results.push(imp_cong_rule(&eq, &reflexive(&b)?)?);
                }
            }
            for eq in self.goal(&b, asm, names)? {
                results.push(imp_cong_rule(&reflexive(&a)?, &eq)?);
            }
        } else if !asm {
            return self.within(term, names);
        }
        Ok(results)
    }
}

pub(super) fn tactic(
    context: &ProofContext,
    rules: &[Thm],
    asm: bool,
    occurrences: &[usize],
) -> Res<Tactic> {
    let simp = SimpContext {
        simpset: context.simpset.clone(),
        bounds: 0,
    };
    let mut rewrites = Vec::new();
    for rule in rules {
        for equation in (simp.simpset.mk_rews.mk)(rule, &simp)? {
            if nprems(&equation) != 0 {
                return Err(Error::Unsupported(
                    "Isabelle's substitution with conditional rewrite rules".into(),
                ));
            }
            let (lhs, _) = dest_equals(&equation.prop)?;
            if !is_first_order(&lhs) {
                return Err(Error::Unsupported(
                    "Isabelle's higher-order substitution unifiers".into(),
                ));
            }
            rewrites.push(Rewrite { equation, lhs });
        }
    }
    let rewrites: Rc<[Rewrite]> = rewrites.into();
    let mut occurrences = occurrences.to_vec();
    occurrences.sort_by(|a, b| b.cmp(a));
    let mut tactic = all_tac();
    for occurrence in occurrences {
        let rewrites = rewrites.clone();
        tactic = then_tac(
            tactic,
            Rc::new(move |state| {
                if nprems(&state) == 0 {
                    return Ok(empty_seq());
                }
                let goal = prem_of(&state, 1)?;
                if maxidx_of_term(&goal, -1) >= 0 {
                    return Err(Error::Unsupported(
                        "Isabelle's substitution in a schematic goal".into(),
                    ));
                }
                let mut results = Vec::new();
                for rewrite in rewrites.iter() {
                    let names = std::iter::once(&rewrite.equation.prop)
                        .chain(rewrite.equation.hyps.iter())
                        .fold(add_free_names(&goal, Vec::new()), |names, term| {
                            add_free_names(term, names)
                        });
                    let matches = rewrite.goal(&goal, asm, &make_name_context(&names))?;
                    if occurrence == 0 {
                        results.extend(matches);
                    } else if let Some(selected) = matches.into_iter().nth(occurrence - 1) {
                        results.push(selected);
                    }
                }
                Ok(maps_seq(
                    move |eq| {
                        let convert = Rc::new(move |_: &Term| Ok(eq.clone())) as Conversion;
                        Ok(single_seq(gconv_rule(&convert, 1, &state)?))
                    },
                    seq_of_list(results),
                ))
            }),
        );
    }
    Ok(select_goal(tactic)(1))
}

#[cfg(test)]
mod tests {
    use prove_decide::{Limits, Verdict};

    #[test]
    fn rewrites_the_selected_occurrences_of_an_equation() {
        for (proof, proved) in [
            (r#"shows "a=b" by (subst h, rule refl)"#, true),
            (r#"shows "a=b" by (subst (2) h, rule refl)"#, false),
            (r#"shows "a=a" by (subst (1 2) h, rule refl)"#, true),
            (r#"shows "a=a" by (subst (2) h, rule refl)"#, false),
            (
                r#"shows "(a=a) = (a=b)" by (subst (1) h, rule refl)"#,
                false,
            ),
            (r#"shows "(a=a) = (a=b)" by (subst (2) h, rule refl)"#, true),
            (r#"shows "a ==> b" by (subst (asm) h, assumption)"#, true),
            (r#"shows "a ==> c" by (subst (asm) h, assumption)"#, false),
            (r#"shows "b=a" by (subst h[symmetric], rule refl)"#, true),
            (
                r#"shows "b ==> a" by (subst (asm) h[symmetric], assumption)"#,
                true,
            ),
            (
                r#"shows "\<And>x. (x=a) = (x=b)" by (subst h, rule refl)"#,
                true,
            ),
            (r#"shows "\<And>a. a=b" by (subst h, rule refl)"#, false),
            (r#"shows "a=c" by (subst h, rule refl)"#, false),
        ] {
            let text = format!(
                r#"theory Subst imports Constant Zenon begin lemma t: fixes a b c assumes h: "a=b" {proof} end"#
            );
            let result = crate::decide(&text, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(
                result.verdict == Verdict::Unsat,
                proved,
                "{proof}: {result:?}"
            );
        }
    }
}
