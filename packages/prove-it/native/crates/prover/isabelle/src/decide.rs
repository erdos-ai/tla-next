use std::collections::HashMap;
use std::rc::Rc;

use prove_decide::{DecideError, Decision, Limits, Statistic, Verdict};

use crate::error::{Error, Res, error_exn};
use crate::isar::execution;
use crate::isar::inner_syntax::{Ast, parse_prop};
use crate::isar::method::{ProofContext, ProofText, parse_by};
use crate::isar::statement::{Statement, read_checking_statement, theory_scope};
use crate::isar::structured::{
    CheckingLemma, ClaimKind, FactRef, Proof, ProofBlock, Step, parse_checking_theory,
};
use crate::pure::drule::zero_var_indexes;
use crate::pure::interrupt::with_limits;
use crate::pure::logic::protect;
use crate::pure::term::{Term, Typ, TypNode, aconv, add_free_names, fold_atyps, fold_types};
use crate::pure::thm::{Thm, generalize_types_and_terms, implies_intr};
use crate::tla::context::load_proof_context;
use crate::tla::logic::load_logic;

fn concluded(thm: &Thm, prop: &Term, statement: &Statement) -> bool {
    thm.tpairs.is_empty()
        && aconv(&thm.prop, prop)
        && thm.hyps.iter().all(|hyp| {
            statement
                .assumptions
                .iter()
                .any(|assumption| aconv(hyp, assumption))
        })
}

fn export(statement: &Statement, theorem: Thm) -> Res<Thm> {
    let rule = statement
        .assumptions
        .iter()
        .rev()
        .try_fold(theorem, |rule, hyp| implies_intr(hyp, &rule))?;
    let names = add_free_names(&rule.prop, Vec::new());
    let mut tfrees = Vec::new();
    let mut collect = |ty: &Typ, ()| {
        if let TypNode::TFree { name, .. } = &**ty
            && !tfrees.contains(name)
        {
            tfrees.push(name.clone());
        }
    };
    fold_types(
        &mut |ty, ()| fold_atyps(&mut collect, ty, ()),
        &rule.prop,
        (),
    );
    zero_var_indexes(&generalize_types_and_terms(
        &tfrees,
        &names,
        rule.maxidx + 1,
        &rule,
    )?)
}

fn direct_show(lemma: &CheckingLemma) -> Res<Option<(&[FactRef], ProofText)>> {
    if let Proof::Block(ProofBlock {
        initial: None,
        cases,
    }) = &lemma.proof
        && let [case] = cases.as_slice()
        && let [
            Step::Claim {
                kind: ClaimKind::Show,
                props,
                using,
                proof: Proof::By { initial, terminal },
                ..
            },
        ] = case.as_slice()
        && let [prop] = props.as_slice()
        && prop.patterns.is_empty()
        && lemma.shows.patterns.contains(&prop.prop)
        && let Ast::Var { name, index } = &*parse_prop(&prop.prop)?
        && (*index != 0 || !matches!(name.as_ref(), "thesis" | "this" | "dddot"))
    {
        return Ok(Some((using, parse_by(initial, terminal.as_deref())?)));
    }
    Ok(None)
}

fn with_previous(
    base: &Rc<ProofContext>,
    previous: Rc<HashMap<String, Vec<Thm>>>,
) -> Rc<ProofContext> {
    if previous.is_empty() {
        return base.clone();
    }
    let global = base.get_fact.clone();
    Rc::new(ProofContext {
        get_fact: Rc::new(move |name| match previous.get(name) {
            Some(thms) => Ok(thms.clone()),
            None => global(name),
        }),
        ..(**base).clone()
    })
}

fn is_proved(text: &str) -> Res<bool> {
    let theory = parse_checking_theory(text)?;
    // Zenon itself imports Constant. The bundled context represents precisely this heap.
    if !theory.imports.iter().any(|name| name == "Zenon")
        || theory
            .imports
            .iter()
            .any(|name| !matches!(name.as_str(), "Zenon" | "Constant"))
    {
        return Err(Error::Unsupported(
            "Isabelle theory imports outside tlapm's Constant Zenon context".into(),
        ));
    }
    let scope = Rc::new(theory_scope(&load_logic(), &theory.name, &theory.consts)?);
    let context = load_proof_context()?;
    let mut previous = Rc::new(HashMap::new());
    for (i, lemma) in theory.lemmas.iter().enumerate() {
        let qualified = format!("{}.{}", theory.name, lemma.name);
        if previous.contains_key(&qualified) {
            return Err(error_exn(format!("Duplicate fact: {qualified}")));
        }
        let (statement, binds, named) = read_checking_statement(scope.clone(), lemma)?;
        let context = with_previous(&context, previous.clone());
        let last = i + 1 == theory.lemmas.len();
        if last && let Some((using, method)) = direct_show(lemma)? {
            let result = execution::terminal_goal(
                &context,
                &binds,
                &named,
                &statement.conclusion,
                using,
                &method,
            )?;
            return Ok(result.is_some_and(|thm| {
                concluded(&thm, &protect(statement.conclusion.clone()), &statement)
            }));
        }
        let theorem = execution::prove(
            &context,
            &binds,
            &named,
            &statement.conclusion,
            &lemma.proof,
        )?;
        if !concluded(&theorem, &statement.conclusion, &statement) {
            return Ok(false);
        }
        if !last {
            let exported = vec![export(&statement, theorem)?];
            drop(context);
            let previous = Rc::make_mut(&mut previous);
            previous.insert(lemma.name.clone(), exported.clone());
            previous.insert(qualified, exported);
        }
    }
    Ok(true)
}

/// decideIsabelle: unsat when the proof proves the statement, unknown when it fails or gives up.
pub fn decide(text: &str, limits: &Limits) -> Result<Decision, DecideError> {
    if !text.is_ascii() {
        return Err(DecideError::Prover(
            "Isabelle's port reads ASCII theories only".into(),
        ));
    }
    let outcome = with_limits(limits, || is_proved(text));
    let (verdict, stop) = match outcome {
        Ok(true) => (Verdict::Unsat, None),
        Ok(false) => (Verdict::Unknown, None),
        Err(Error::Isabelle(exception, _)) => (Verdict::Unknown, Some(exception.name())),
        Err(Error::Unsupported(what)) => return Err(DecideError::Declined(what)),
        // Poly/ML grows its stack instead, until Isabelle runs out of memory, which tlapm counts
        // as a failure. The TypeScript answers unknown on JavaScript's stack overflow; in
        // WebAssembly the host's stack is the limit, so the port doesn't guess.
        #[cfg(not(target_arch = "wasm32"))]
        Err(Error::Stack) => (Verdict::Unknown, Some("stack")),
        #[cfg(target_arch = "wasm32")]
        Err(Error::Stack) => {
            return Err(DecideError::Declined(
                "Isabelle's proof recursed deeper than WebAssembly's stack allows".into(),
            ));
        }
        Err(error) => {
            return Err(DecideError::Prover(format!(
                "Isabelle's port let an internal exception escape: {error:?}"
            )));
        }
    };
    let mut statistics = Vec::new();
    if let Some(stop) = stop {
        statistics.push(("stop", Statistic::Text(stop.into())));
    }
    statistics.push(("steps", Statistic::Count(limits.steps())));
    Ok(Decision {
        verdict,
        statistics,
    })
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::*;

    macro_rules! fixtures {
        ($($name:literal),* $(,)?) => {
            [$((
                $name,
                include_str!(concat!("../../../../../tests/fixtures/isabelle/", $name, ".thy")),
            )),*]
        };
    }

    const FIXTURES: [(&str, &str); 13] = fixtures!(
        "AllocatorImplementation_proof-127",
        "AllocatorImplementation_proof-33",
        "AtomicBakeryWithoutSMT-465",
        "AtomicBakeryWithoutSMT-6",
        "FiniteSetTheorems_proofs-453",
        "Level_test-1",
        "NaturalsInduction_proofs-1",
        "Paxos-109",
        "Sets-183",
        "TLAPS-2",
        "constantfcn_test-1",
        "function_except_tuple_soundness_gh201_test-1",
        "setequal-zenon",
    );

    fn read_theory(name: &str) -> &'static str {
        FIXTURES
            .iter()
            .find(|(known, _)| *known == name)
            .unwrap_or_else(|| panic!("no fixture {name}"))
            .1
    }

    fn replace_shows(text: &str, replacement: &str) -> String {
        let start = text.find("\nshows \"").unwrap() + 1;
        let end = start + "shows \"".len();
        let close = end + text[end..].find('"').unwrap() + 1;
        format!("{}{replacement}{}", &text[..start], &text[close..])
    }

    fn remove_assumes(text: &str) -> String {
        let start = text.find("\nassumes ").unwrap() + 1;
        let end = start + text[start..].find('\n').unwrap() + 1;
        format!("{}{}", &text[..start], &text[end..])
    }

    fn false_goal() -> String {
        remove_assumes(read_theory("function_except_tuple_soundness_gh201_test-1"))
            .replace("using assms by", "by")
    }

    fn case_text(name: &str) -> String {
        let (kind, argument) = name.split_once(':').unwrap();
        match kind {
            "thy" => read_theory(argument).into(),
            "and" => replace_shows(read_theory(argument), "shows \"\\<and\""),
            "noassms" => read_theory(argument).replace("using assms by", "by"),
            "false" => false_goal().replace("by auto", &format!("by {argument}")),
            _ => panic!("no case {name}"),
        }
    }

    fn decide_on_stack(text: String, time_limit: f64, step_limit: Option<u64>) -> Decision {
        std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn(move || {
                decide(&text, &Limits::new(time_limit, step_limit, None))
                    .unwrap_or_else(|error| panic!("declined: {error:?}"))
            })
            .unwrap()
            .join()
            .unwrap()
    }

    fn decide_text(text: String) -> Decision {
        decide_on_stack(text, 30_000.0, None)
    }

    fn get_stop(decision: &Decision) -> Option<&str> {
        decision
            .statistics
            .iter()
            .find_map(|(name, statistic)| match (name, statistic) {
                (&"stop", Statistic::Text(stop)) => Some(stop.as_str()),
                _ => None,
            })
    }

    #[test]
    fn gives_isabelles_verdict_on_tlapms_theories() {
        let cases = [
            ("AllocatorImplementation_proof-33", "auto", Verdict::Unsat),
            (
                "AllocatorImplementation_proof-127",
                "iprover",
                Verdict::Unsat,
            ),
            ("FiniteSetTheorems_proofs-453", "blast", Verdict::Unsat),
            ("Sets-183", "force", Verdict::Unsat),
            ("TLAPS-2", "(auto intro: inIrrefl)", Verdict::Unsat),
            (
                "NaturalsInduction_proofs-1",
                "(intro natInduct, auto)",
                Verdict::Unsat,
            ),
            (
                "AtomicBakeryWithoutSMT-6",
                "(auto dest: int_leq_less_trans)",
                Verdict::Unsat,
            ),
            (
                "AtomicBakeryWithoutSMT-465",
                "clarsimp auto?",
                Verdict::Unsat,
            ),
            (
                "function_except_tuple_soundness_gh201_test-1",
                "auto",
                Verdict::Unknown,
            ),
            ("constantfcn_test-1", "auto", Verdict::Unknown),
        ];
        for (name, method, verdict) in cases {
            let text = read_theory(name);
            assert!(text.contains(&format!("by {method}\n")), "{name}");
            assert_eq!(decide_text(text.into()).verdict, verdict, "{name}");
        }
    }

    #[test]
    fn checks_the_zenon_theory_and_each_of_its_intermediate_claims() {
        let theory = read_theory("setequal-zenon");
        assert_eq!(decide_text(theory.into()).verdict, Verdict::Unsat);
        let bad = theory.replacen("rule zenon_notin_cup_0", "rule zenon_notin_cup_1", 1);
        assert_ne!(theory, bad);
        assert_eq!(decide_text(bad).verdict, Verdict::Unknown);
    }

    #[test]
    fn checks_the_statements_of_all_lemmas_in_their_own_scopes() {
        let theory = r#"theory T imports Constant Zenon begin
            lemma first: fixes x assumes h: "x" shows "x" proof - show "x" using h . qed
            lemma second: fixes y assumes g: "y" shows "y" by (rule first[OF g])
            end"#;
        assert_eq!(decide_text(theory.into()).verdict, Verdict::Unsat);
        assert_eq!(
            decide_text(theory.replace("first[OF g]", "first[OF h]")).verdict,
            Verdict::Unknown
        );
        assert_eq!(
            decide_text(theory.replace("lemma second:", "lemma first:")).verdict,
            Verdict::Unknown
        );
    }

    #[test]
    fn exports_polymorphic_lemmas_for_later_proofs() {
        let theory = r#"theory ReuseType imports Constant Zenon begin
            lemma poly: fixes x shows "x == x" by (rule Pure.reflexive)
            lemma concrete: shows "TRUE == TRUE" by (rule ReuseType.poly)
            lemma fun: shows "(\<lambda>x. x) == (\<lambda>x. x)" by (rule poly)
            end"#;
        assert_eq!(decide_text(theory.into()).verdict, Verdict::Unsat);
        assert_eq!(
            decide_text(theory.replace("TRUE == TRUE", "FALSE == TRUE")).verdict,
            Verdict::Unknown
        );
    }

    #[test]
    fn exports_polymorphic_local_claims_for_later_steps() {
        let theory = r#"theory ReuseLocalType imports Constant Zenon begin
            lemma l: fixes spare shows "TRUE == TRUE"
            proof -
              have r: "\<And>x. x == x" by (rule Pure.reflexive)
              show "TRUE == TRUE" by (rule r)
            qed
            end"#;
        assert_eq!(decide_text(theory.into()).verdict, Verdict::Unsat);
        assert_eq!(
            decide_text(theory.replace(r#"show "TRUE == TRUE""#, r#"show "FALSE == TRUE""#))
                .verdict,
            Verdict::Unknown
        );
    }

    #[test]
    fn declines_theories_or_ml_commands_outside_the_generated_language() {
        let goal = read_theory("TLAPS-2");
        for text in [
            format!("section \\<open>Heading\\<close>\n{goal}"),
            goal.replace("imports Constant Zenon", "imports Main"),
            goal.replace("begin", r#"begin ML_command \<open>error "broken"\<close>"#),
            goal.replace(
                "proof -",
                r#"proof - ML_command \<open>error "broken"\<close>"#,
            ),
            r#"theory Tests imports Constant begin text \<open>Regressions.\<close> end"#.into(),
        ] {
            assert!(
                matches!(
                    decide(&text, &Limits::new(30_000.0, None, None)),
                    Err(DecideError::Declined(_))
                ),
                "{text}"
            );
        }
    }

    #[test]
    fn answers_unknown_for_a_theory_tlapm_stopped_writing_partway() {
        assert_eq!(
            decide_text(read_theory("Level_test-1").into()).verdict,
            Verdict::Unknown
        );
    }

    #[test]
    fn answers_unknown_for_a_symbol_that_never_closes() {
        let text = case_text("and:constantfcn_test-1");
        assert!(text.contains("shows \"\\<and\""));
        let decision = decide_text(text);
        assert_eq!(decision.verdict, Verdict::Unknown);
        assert_eq!(get_stop(&decision), Some("ERROR"));
    }

    #[test]
    fn answers_unknown_when_the_simplifier_runs_out_of_stack() {
        assert_eq!(
            decide_text(read_theory("Paxos-109").into()).verdict,
            Verdict::Unknown
        );
    }

    #[test]
    fn doesnt_prove_a_theory_without_its_assumptions() {
        for name in [
            "AllocatorImplementation_proof-33",
            "AllocatorImplementation_proof-127",
            "FiniteSetTheorems_proofs-453",
            "Sets-183",
        ] {
            assert!(read_theory(name).contains("using assms by"), "{name}");
            assert_eq!(
                decide_text(case_text(&format!("noassms:{name}"))).verdict,
                Verdict::Unknown,
                "{name}"
            );
        }
    }

    #[test]
    fn doesnt_prove_false() {
        assert!(false_goal().contains("shows \"(FALSE)\""));
        for method in ["auto", "blast", "iprover", "force", "clarsimp auto?"] {
            assert_eq!(
                decide_text(case_text(&format!("false:{method}"))).verdict,
                Verdict::Unknown,
                "{method}"
            );
        }
    }

    #[test]
    fn fails_on_a_theory_that_is_not_ascii() {
        let limits = Limits::new(f64::INFINITY, None, None);
        assert_eq!(
            decide("theory \u{e9}", &limits),
            Err(DecideError::Prover(
                "Isabelle's port reads ASCII theories only".into()
            ))
        );
    }

    #[test]
    fn matches_the_typescript_under_a_step_limit() {
        let mut differences = Vec::new();
        for line in include_str!("../testdata/decide.txt").lines() {
            if line.starts_with('#') {
                continue;
            }
            let fields: Vec<&str> = line.split('\t').collect();
            let [name, limit, verdict, stop, steps] = fields[..] else {
                panic!("a malformed line: {line}");
            };
            let start = Instant::now();
            let decision =
                decide_on_stack(case_text(name), f64::INFINITY, Some(limit.parse().unwrap()));
            let actual_stop = get_stop(&decision).unwrap_or("-");
            let actual_steps = match decision.statistics.last() {
                Some(("steps", Statistic::Count(count))) => count.to_string(),
                _ => panic!("no steps for {name}"),
            };
            let actual = format!("{}\t{actual_stop}\t{actual_steps}", decision.verdict.name());
            eprintln!("{name}\t{limit}\t{actual}\t{:?}", start.elapsed());
            let is_same = if stop == "stack" {
                decision.verdict == Verdict::Unknown
                    && ["stack", "Interrupt"].contains(&actual_stop)
            } else {
                actual == format!("{verdict}\t{stop}\t{steps}")
            };
            if !is_same {
                differences.push(format!(
                    "{name} under {limit}: TypeScript {verdict} {stop} {steps}, Rust {actual}"
                ));
            }
        }
        assert!(differences.is_empty(), "{}", differences.join("\n"));
    }
}
