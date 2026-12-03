use std::collections::HashMap;
use std::rc::Rc;

use prove_decide::{DecideError, Decision, Limits, Statistic, Verdict};

use crate::error::{Error, Res, error_exn};
use crate::isar::binds::BindContext;
use crate::isar::execution;
use crate::isar::method::{ProofContext, parse_by, resolve_fact};
use crate::isar::statement::{Statement, declare_constants, read_checking_statement, theory_scope};
use crate::isar::structured::{TheoryCommand, parse_checking_theory};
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
    generalize_fact(rule)
}

fn generalize_fact(rule: Thm) -> Res<Thm> {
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
    let mut scope = Rc::new(theory_scope(&load_logic(), &theory.name, &[])?);
    let context = load_proof_context()?;
    let mut previous = Rc::new(HashMap::new());
    for (i, command) in theory.commands.iter().enumerate() {
        let context = with_previous(&context, previous.clone());
        let mut facts_to_note = Vec::new();
        match command {
            TheoryCommand::Consts(consts) => {
                declare_constants(Rc::make_mut(&mut scope), &theory.name, consts)?;
            }
            TheoryCommand::Lemmas { name, facts } => {
                let binds = BindContext::new(scope.clone(), Rc::default());
                let context = ProofContext {
                    bind_context: Rc::new(binds),
                    ..(*context).clone()
                };
                let mut resolved = Vec::new();
                for reference in facts {
                    for thm in resolve_fact(&context, reference)? {
                        resolved.push(generalize_fact(thm)?);
                    }
                }
                facts_to_note.push((name, resolved));
            }
            TheoryCommand::Lemma(lemma) => {
                let (statement, binds, named) = read_checking_statement(scope.clone(), lemma)?;
                let last = i + 1 == theory.commands.len();
                if last
                    && lemma.using.is_empty()
                    && lemma.groups.iter().all(|(name, _)| name.is_none())
                    && let Some((using, initial, terminal)) = lemma.direct_show()?
                {
                    let qualified = format!("{}.{}", theory.name, lemma.name);
                    if previous.contains_key(&qualified) {
                        return Err(error_exn(format!("Duplicate fact: {qualified}")));
                    }
                    let result = execution::terminal_goal(
                        &context,
                        &binds,
                        &named,
                        &statement.conclusion,
                        using,
                        &parse_by(initial, terminal)?,
                    )?;
                    return Ok(result.is_some_and(|thm| {
                        concluded(&thm, &protect(statement.conclusion.clone()), &statement)
                    }));
                }
                let theorem =
                    execution::prove(&context, &binds, &named, &statement.conclusion, lemma)?;
                if !concluded(&theorem, &statement.conclusion, &statement) {
                    return Ok(false);
                }
                let facts = if lemma.shows.len() == 1 {
                    vec![theorem]
                } else {
                    crate::isar::conjunction::results(theorem, &lemma.groups)?
                };
                let facts = facts
                    .into_iter()
                    .map(|thm| export(&statement, thm))
                    .collect::<Res<Vec<_>>>()?;
                let mut rest = facts.as_slice();
                for (name, count) in &lemma.groups {
                    let (group, next) = rest.split_at(*count);
                    if let Some(name) = name {
                        facts_to_note.push((name, group.to_vec()));
                    }
                    rest = next;
                }
                if !lemma.name.is_empty() {
                    facts_to_note.push((&lemma.name, facts));
                }
            }
        }
        drop(context);
        let previous = Rc::make_mut(&mut previous);
        for (name, facts) in facts_to_note {
            let qualified = format!("{}.{name}", theory.name);
            if previous.insert(qualified.clone(), facts.clone()).is_some() {
                return Err(error_exn(format!("Duplicate fact: {qualified}")));
            }
            previous.insert(name.clone(), facts);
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
    fn checks_theorem_declarations_in_source_order() {
        let source = r#"theory Ordered imports Constant Zenon begin
            theorem before: "A(x) == A(x)" by (rule Pure.reflexive)
            consts A :: c
            lemma id: fixes P :: c and unused :: "c => c" assumes "P" shows "P" using assms .
            lemmas copies = id before
            corollary after: assumes h: "A" and "TRUE" shows "A" using h by (rule Ordered.copies)
            proposition "A == A" by (rule Pure.reflexive)
            end"#;
        assert_eq!(decide_text(source.into()).verdict, Verdict::Unsat);
        for invalid in [
            source.replace("A(x) == A(x)", "A(x) == x"),
            source.replace("consts A :: c", "consts A :: c A :: c"),
            source.replace("P :: c", r#"P :: "c => c""#),
            source.replace("lemmas copies = id before", "lemmas copies = after"),
            source.replace("lemmas copies = id before", "lemmas id = before"),
            source.replace("Ordered.copies", "before"),
            source.replace(r#"proposition "A == A""#, r#"proposition "A(x) == A(x)""#),
        ] {
            assert_eq!(
                decide_text(invalid.clone()).verdict,
                Verdict::Unknown,
                "{invalid}"
            );
        }
    }

    #[test]
    fn qualified_constants_have_their_declared_types() {
        let theory = r#"theory Scoped imports Constant Zenon begin
            consts f :: c
            lemma "Scoped.f == f" by (rule Pure.reflexive) end"#;
        assert_eq!(decide_text(theory.into()).verdict, Verdict::Unsat);
        for invalid in ["Scoped.f(x) == Scoped.f(x)", "Missing.f == Missing.f"] {
            assert_eq!(
                decide_text(theory.replace("Scoped.f == f", invalid)).verdict,
                Verdict::Unknown
            );
        }
    }

    #[test]
    fn rejects_qualified_declaration_bindings() {
        for declaration in [
            r#"consts Pure.A :: c lemma "Pure.A == Pure.A" by (rule Pure.reflexive)"#,
            r#"lemma Pure.reflexive: TRUE by auto"#,
            r#"lemma fixes Pure.X :: c shows TRUE by auto"#,
            r#"lemma TRUE proof - fix Pure.X show TRUE by auto qed"#,
            r#"lemma TRUE proof - define Pure.X where "Pure.X == TRUE" show TRUE by auto qed"#,
            r#"lemmas Pure.reflexive = refl lemma "x=x" by (rule Pure.reflexive)"#,
            r#"lemma TRUE proof - have Pure.reflexive: TRUE by auto thus TRUE . qed"#,
            r#"lemma "x=x" proof - note Pure.reflexive = refl thus "x=x" . qed"#,
        ] {
            let text = format!("theory Names imports Constant Zenon begin {declaration} end");
            assert_eq!(decide_text(text).verdict, Verdict::Unknown, "{declaration}");
        }
    }

    #[test]
    fn grouped_assumptions_preserve_their_fact_binding() {
        let theory = r#"theory Groups imports Constant Zenon begin
            lemma g: assumes hs: \<open>P\<close> Q and R shows \<open>P & Q\<close> using hs by auto
            end"#;
        assert_eq!(decide_text(theory.into()).verdict, Verdict::Unsat);
        assert_eq!(
            decide_text(theory.replace("P & Q", "R")).verdict,
            Verdict::Unknown
        );
    }

    #[test]
    fn checks_and_exports_each_stated_conclusion() {
        let theory = r#"theory Results imports Constant Zenon begin
            lemma triple: shows one: "TRUE" and two: "FALSE = FALSE" "0 = 0" by auto
            lemma same: "FALSE = FALSE" and zero: "0 = 0" proof -
              show "FALSE = FALSE" by (rule two(1))
              show "0 = 0" by (rule Results.triple(3))
            qed
            lemma "TRUE" by (rule Results.one)
            lemma "0 = 0" by (rule zero)
            end"#;
        assert_eq!(decide_text(theory.into()).verdict, Verdict::Unsat);
        for (from, to) in [
            ("two(1)", "two(3)"),
            ("two(1)", "one"),
            ("0 = 0\" by auto", "0 = 1\" by auto"),
            ("one:", "triple:"),
            ("two:", "one:"),
            ("show \"FALSE = FALSE\"", "show ?thesis"),
        ] {
            assert_eq!(
                decide_text(theory.replacen(from, to, 1)).verdict,
                Verdict::Unknown,
                "{to}"
            );
        }
    }

    #[test]
    fn reads_quoted_fixes_in_zenon_auxiliary_proofs() {
        let theory = r#"theory QuotedFix imports Constant Zenon begin
            lemma "!! x::c. x = x" proof - fix "x" show "x = x" by simp qed
            lemma fixes "y" :: c shows "y = y" by simp end"#;
        assert_eq!(decide_text(theory.into()).verdict, Verdict::Unsat);
        for (from, to) in [
            (r#"fix "x""#, r#"fix "x" "x""#),
            (r#"fixes "y""#, r#"fixes "y z""#),
        ] {
            assert_eq!(
                decide_text(theory.replace(from, to)).verdict,
                Verdict::Unknown
            );
        }
    }

    #[test]
    fn registers_the_result_of_theorem_attributes() {
        let theory = r#"theory Aliases imports Constant Zenon begin
            theorem refl: "x == x" by (rule Pure.reflexive)
            lemmas truth = refl[where x = TRUE]
            proposition "TRUE == TRUE" by (rule truth)
            end"#;
        assert_eq!(decide_text(theory.into()).verdict, Verdict::Unsat);
        assert_eq!(
            decide_text(theory.replace("TRUE == TRUE", "FALSE == FALSE")).verdict,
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
