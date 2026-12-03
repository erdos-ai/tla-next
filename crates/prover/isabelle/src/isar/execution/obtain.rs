//! Generalized elimination rules and their context export, after Isabelle's Pure/Isar/obtain.ML.

use super::*;
use crate::isar::structured::ObtainClause;
use crate::pure::drule::gen_all;
use crate::pure::logic::{all_const, list_implies, occs, strip_imp_prems};
use crate::pure::term::{
    TermNode, abstract_over, empty_sort, mk_abs, mk_app, mk_const, mk_free, mk_tfree, mk_type,
};
use crate::pure::thm::{forall_elim, forall_intr, implies_elim};

struct Clause {
    parameters: Vec<Term>,
    propositions: Vec<Term>,
    premise: Term,
    bindings: BindContext,
    explicit: Vec<crate::isar::binds::Indexname>,
}

fn quantify(parameter: &Term, body: Term) -> Term {
    let TermNode::Free { name, ty } = &**parameter else {
        unreachable!()
    };
    mk_app(
        all_const(ty.clone()),
        mk_abs(name.clone(), ty.clone(), abstract_over(parameter, &body)),
    )
}

impl Clause {
    fn read(context: &BindContext, clause: &ObtainClause, thesis: &Term) -> Res<Self> {
        let mut bindings = context.clone();
        bindings.add_fixes(&clause.fixes)?;
        let (propositions, explicit) = bindings.read_stated_props(&clause.props)?;
        for prop in &propositions {
            bindings.declare_term(prop);
        }
        let mut parameters = Vec::new();
        for (name, _) in &clause.fixes {
            let ty = match bindings.fixed_types.get(name.as_str()) {
                Some(ty) => ty.clone(),
                None => {
                    let mut fresh = "'a".to_owned();
                    let used = bindings.fixed_tfrees();
                    while used.contains(fresh.as_str()) {
                        fresh = crate::pure::name::bump_string(&fresh);
                    }
                    let ty = mk_tfree(fresh.as_str(), empty_sort());
                    Rc::make_mut(&mut bindings.fixed_types)
                        .insert(name.as_str().into(), ty.clone());
                    ty
                }
            };
            parameters.push(mk_free(name.as_str(), ty));
        }
        let premise = parameters
            .iter()
            .rev()
            .fold(list_implies(&propositions, thesis.clone()), |body, p| {
                quantify(p, body)
            });
        Ok(Self {
            parameters,
            propositions,
            premise,
            bindings,
            explicit,
        })
    }
}

pub(super) struct Obtained {
    parameters: Vec<Term>,
    assumptions: Vec<Term>,
    rule: Thm,
}

impl Obtained {
    pub(super) fn export(&self, shown: &Thm) -> Res<Thm> {
        if self.parameters.iter().any(|p| occs(p, &shown.prop)) {
            return Err(error_exn("Result contains obtained parameters"));
        }
        let premises = strip_imp_prems(&shown.prop);
        let mut proof = shown.clone();
        for premise in &premises {
            proof = implies_elim(&proof, &assume(premise.clone())?)?;
        }
        let conclusion = proof
            .prop
            .dest_app()
            .filter(|(head, _)| head.is_const_named("PredicateLogic.Trueprop"))
            .ok_or_else(|| {
                error_exn("Conclusion in obtained context must be object-logic judgment")
            })?
            .1;
        let rule = forall_elim(conclusion, &self.rule)?;
        for assumption in self.assumptions.iter().rev() {
            proof = implies_intr(assumption, &proof)?;
        }
        for parameter in self.parameters.iter().rev() {
            proof = forall_intr(parameter, &proof)?;
        }
        let result = implies_elim(&rule, &proof)?;
        premises
            .iter()
            .rev()
            .try_fold(result, |th, prem| implies_intr(prem, &th))
    }
}

impl Context {
    fn elimination_rule(
        &self,
        clauses: &[ObtainClause],
        chained: &[Thm],
        using: &[FactRef],
        proof: &Proof,
    ) -> Res<(Vec<Clause>, Thm)> {
        let value = mk_type("PredicateLogic.c", vec![]);
        // The internal name cannot be written in outer or inner syntax.
        let mut name = ":thesis".to_owned();
        while self.binds.fixed_types.contains_key(name.as_str()) {
            name.push(':');
        }
        let param = mk_free(name.as_str(), value);
        let trueprop_type = self.binds.scope.consts["PredicateLogic.Trueprop"]
            .ty
            .clone();
        let thesis = mk_app(
            mk_const("PredicateLogic.Trueprop", trueprop_type),
            param.clone(),
        );
        let prepared = clauses
            .iter()
            .map(|clause| Clause::read(&self.binds, clause, &thesis))
            .collect::<Res<Vec<_>>>()?;
        let mut body = self.clone();
        body.binds.declare_term(&param);
        let mut inserted = Vec::new();
        for (clause, item) in clauses.iter().zip(&prepared) {
            let fact = norm_hhf(&assume(item.premise.clone())?)?;
            if let Some(name) = &clause.name {
                body.named.insert(name.clone(), vec![fact.clone()]);
            }
            body.local_facts.push(fact.clone());
            inserted.push(fact);
        }
        body.named.insert("that".into(), inserted.clone());
        let mut rule = body.claim_with_insert(&thesis, proof, chained, using, &inserted, false)?;
        for clause in prepared.iter().rev() {
            rule = implies_intr(&clause.premise, &rule)?;
        }
        Ok((prepared, forall_intr(&param, &rule)?))
    }

    pub(super) fn consider(
        &mut self,
        clauses: &[ObtainClause],
        chained: &[Thm],
        using: &[FactRef],
        proof: &Proof,
    ) -> Res<()> {
        let (_, rule) = self.elimination_rule(clauses, chained, using, proof)?;
        let rule = gen_all(&rule)?;
        self.binds.bind_fact(&rule.prop, &[])?;
        let names = clauses
            .iter()
            .enumerate()
            .map(|(index, clause)| {
                clause
                    .name
                    .as_deref()
                    .and_then(|name| name.rsplit('.').next())
                    .map_or_else(|| (index + 1).to_string(), str::to_owned)
            })
            .collect();
        self.considered.push((rule.clone(), names));
        self.note(&None, vec![rule]);
        Ok(())
    }

    pub(super) fn obtain(
        &mut self,
        clause: &ObtainClause,
        chained: &[Thm],
        using: &[FactRef],
        proof: &Proof,
    ) -> Res<Obtained> {
        let (mut clauses, rule) =
            self.elimination_rule(std::slice::from_ref(clause), chained, using, proof)?;
        let prepared = clauses.pop().expect("one obtain clause");
        self.binds = prepared.bindings;
        let facts = prepared
            .propositions
            .iter()
            .map(|prop| norm_hhf(&assume(prop.clone())?))
            .collect::<Res<Vec<_>>>()?;
        if let Some(last) = prepared.propositions.last() {
            self.binds.bind_fact(last, &prepared.explicit)?;
        }
        self.note_groups(&clause.groups, facts)?;
        Ok(Obtained {
            parameters: prepared.parameters,
            assumptions: prepared.propositions,
            rule,
        })
    }
}

#[cfg(test)]
mod tests {
    use prove_decide::{Limits, Verdict};

    #[test]
    fn checks_generalized_elimination_and_witness_scope() {
        for (lemma, verdict) in [
            (
                r#"lemma witnesses: fixes P Q assumes ex: "\<exists>x : P(x) & Q(x)"
                shows "\<exists>x : Q(x)"
                proof -
                  from ex obtain w where pw: "P(w)" and qw: "Q(w)" by blast
                  from qw show ?thesis by (rule exI)
                qed"#,
                Verdict::Unsat,
            ),
            (
                r#"lemma choices: fixes P Q R assumes disj: "P | Q"
                assumes left: "P ==> R" assumes right: "Q ==> R" shows "R"
                proof -
                  from disj consider (l) "P" | (r) "Q" by blast
                  note split = this
                  show ?thesis by (rule split[OF left right])
                qed"#,
                Verdict::Unsat,
            ),
            (
                r#"lemma arbitrary: shows "\<forall>x : x = x"
                proof (rule allI)
                  fix x :: c
                  show "x = x" by (rule refl)
                qed"#,
                Verdict::Unsat,
            ),
            (
                r#"lemma escape: fixes P assumes ex: "\<exists>x : P(x)" shows "\<forall>x : P(x)"
                proof (rule allI)
                  from ex obtain w where p: "P(w)" by blast
                  from p show "P(w)" .
                qed"#,
                Verdict::Unknown,
            ),
            (
                r#"lemma fabricated: shows "TRUE" proof -
                  obtain w where impossible: "w \<noteq> w" by auto
                  show "TRUE" by auto
                qed"#,
                Verdict::Unknown,
            ),
            (
                r#"lemma missing: fixes P Q :: c shows "TRUE" proof -
                  consider "P" | "Q" by blast
                  show "TRUE" by auto
                qed"#,
                Verdict::Unknown,
            ),
        ] {
            let text = format!("theory Elimination imports Constant Zenon begin\n{lemma}\nend");
            let result = crate::decide(&text, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(result.verdict, verdict, "{lemma}");
        }
    }
}
