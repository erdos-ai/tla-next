//! The SMT-LIB parser against the TypeScript it ports: `scripts/smt-parser-tables.ts` parsed every
//! script of `tests/fixtures/smt` and short scripts that reach each error of `smtlib-parser.ts`,
//! and recorded errors and AST identities. The additional native commands and corrected lexer
//! cases have native records and are exercised against Z3 verdicts below.

use std::fs;
use std::path::Path;

use prove_decide::{Limits, Verdict};
use prove_smt::core::ast::{AstManager, SORT_BOOL};
use prove_smt::core::smtlib_parser::parse_smtlib;
use prove_smt::core::solver::check_smt;
use prove_smt::util::error::SmtError;
use prove_smt::util::rlimit::ResourceLimit;

// A text longer than this is recorded as its length and hash.
const MAX_TEXT_LENGTH: usize = 400;

fn get_text_hash(text: &str) -> u32 {
    text.bytes().fold(2166136261, |hash, byte| {
        (hash ^ u32::from(byte)).wrapping_mul(16777619)
    })
}

fn get_short_text(text: &str) -> String {
    if text.len() > MAX_TEXT_LENGTH {
        format!("#{}:{}", text.len(), get_text_hash(text))
    } else {
        text.into()
    }
}

/// A string as `JSON.stringify` writes it.
fn unquote(text: &str) -> String {
    let inner = &text[1..text.len() - 1];
    let mut result = String::new();
    let mut characters = inner.chars();
    while let Some(character) = characters.next() {
        if character != '\\' {
            result.push(character);
            continue;
        }
        match characters.next() {
            Some('"') => result.push('"'),
            Some('\\') => result.push('\\'),
            Some('n') => result.push('\n'),
            Some('t') => result.push('\t'),
            Some('r') => result.push('\r'),
            other => panic!("unexpected escape {other:?} in {text}"),
        }
    }
    result
}

fn get_input(label: &str) -> String {
    if let Some(file) = label.strip_prefix("fixture ") {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../tests/fixtures/smt")
            .join(file);
        return fs::read_to_string(path).unwrap();
    }
    let rest = label.strip_prefix("script ").unwrap();
    let (_, quoted) = rest.split_once(' ').unwrap();
    unquote(quoted)
}

fn get_error_line(error: &SmtError) -> String {
    match error {
        // The TypeScript crashes with a TypeError on a missing term.
        SmtError::Parse(message) if message == "expected a term" => "error TypeError".into(),
        SmtError::Parse(message) => format!("error SmtParseError {message}"),
        SmtError::Unsupported(message) => format!("error SmtUnsupportedError {message}"),
        SmtError::Invariant(message) => format!("error SmtInvariantError {message}"),
        other => format!("error {other:?}"),
    }
}

fn record(text: &str) -> Vec<String> {
    let limits = Limits::new(f64::INFINITY, None, None);
    let mut manager = AstManager::new(ResourceLimit::new(&limits));
    let problem = match parse_smtlib(text, &mut manager, |_, _| Ok(())) {
        Ok(problem) => problem,
        Err(error) => return vec![get_error_line(&error)],
    };
    let mut lines = vec![format!("check-sat {}", problem.has_check_sat)];
    for assertion in &problem.assertions {
        let index = *assertion as usize;
        lines.push(format!(
            "assert {assertion} {} {} {}",
            manager.ids[index],
            manager.hashes[index],
            get_short_text(&manager.to_string(*assertion))
        ));
    }
    for (index, name) in manager.sort_names.iter().enumerate() {
        lines.push(format!("sort {index} {name}"));
    }
    for (index, decl) in manager.func_decls.iter().enumerate() {
        let domain: Vec<String> = decl.domain.iter().map(ToString::to_string).collect();
        lines.push(format!(
            "decl {index} {} {} {} {}:{} {}",
            decl.name,
            decl.family,
            decl.op,
            domain.join(","),
            decl.range,
            decl.small_id
        ));
    }
    lines.push(format!("asts {}", manager.get_num_asts()));
    // A fresh variable takes the next handle, so it counts the expressions.
    let num_nodes = manager.mk_var(1 << 20, SORT_BOOL);
    let ids: Vec<String> = (0..num_nodes)
        .map(|handle| manager.ids[handle as usize].to_string())
        .collect();
    let ref_counts: Vec<String> = (0..num_nodes)
        .map(|handle| manager.get_ref_count(handle).to_string())
        .collect();
    lines.push(format!(
        "nodes {num_nodes} {} {}",
        get_text_hash(&ids.join(",")),
        get_text_hash(&ref_counts.join(","))
    ));
    lines
}

#[test]
fn matches_parser_records() {
    let table = include_str!("../tables/parser.txt");
    let mut blocks: Vec<(&str, Vec<&str>)> = Vec::new();
    for line in table.lines() {
        if line.starts_with("fixture ") || line.starts_with("script ") {
            blocks.push((line, Vec::new()));
        } else {
            blocks.last_mut().unwrap().1.push(line);
        }
    }
    assert!(blocks.len() > 90);
    for (label, expected) in &blocks {
        let actual = record(&get_input(label));
        assert_eq!(&actual, expected, "{label}");
    }
}

fn limit() -> ResourceLimit {
    ResourceLimit::new(&Limits::new(f64::INFINITY, None, None))
}

#[test]
fn first_query_matches_z3_4_8_9() {
    for (script, expected) in [
        (
            "(set-logic ALL)\
             (declare-sort Pair 2)\
             (define-sort Flip (A B) (Pair B A))\
             (define-sort Both (X) (Flip X X))\
             (declare-const x (Both Bool))\
             (declare-fun p ((Pair Bool Bool)) Bool)\
             (assert (p x))\
             (assert (not (p x)))\
             (check-sat)",
            Verdict::Unsat,
        ),
        (
            "(set-logic ALL)\
             (declare-sort Box 1)\
             (declare-fun p ((Box Bool)) Bool)\
             (declare-fun p ((Box Int)) Bool)\
             (declare-const x (Box Bool))\
             (declare-const y (Box Int))\
             (assert (p x))\
             (assert (not (p y)))\
             (check-sat)",
            Verdict::Sat,
        ),
        (
            "(set-logic ALL)\
             (define-fun p ((b Bool)) Bool (exists ((c Bool)) (and b c)))\
             (assert (not (forall ((c Bool)) (= (p c) c))))\
             (check-sat)",
            Verdict::Unsat,
        ),
        (
            "(set-logic ALL)\
             (define-fun minus ((x Int) (y Int)) Int (- x y))\
             (assert (let ((x 1) (y 2)) (let ((x y) (y x)) (= (minus x y) 1))))\
             (check-sat)",
            Verdict::Sat,
        ),
        (
            "(set-logic ALL)\
             (declare-const p Bool)\
             (push 3)\
             (declare-const q Int)\
             (assert false)\
             (pop 2)\
             (declare-const q Bool)\
             (assert (! (not p) :named q1 :named q2))\
             (check-sat-assuming (q2 p))",
            Verdict::Unsat,
        ),
        (
            "(set-logic ALL)\
             (declare-const p Bool)\
             (assert false)\
             (push 2)\
             (declare-const q Bool)\
             (reset-assertions)\
             (assert q)\
             (pop 1)\
             (declare-const q Int)\
             (assert (= q 7))\
             (check-sat-assuming (p))",
            Verdict::Sat,
        ),
        (
            "(set-logic QF_LRA)\
             (declare-const r Real)\
             (assert (= r 2))\
             (assert (not (< r 2.5)))\
             (check-sat)",
            Verdict::Unsat,
        ),
        (
            "(set-logic ALL)\
             (declare-const |12| Bool)\
             (declare-const |(| Bool)\
             (assert |12|)\
             (check-sat-assuming ((=> |(| false true) (not |12|)))",
            Verdict::Unsat,
        ),
        (
            "(set-logic ALL)\
             (declare-const x Int)\
             (declare-const x Real)\
             (assert (= (as x Int) 2))\
             (assert (= (as x Real) 2.5))\
             (check-sat)",
            Verdict::Sat,
        ),
        (
            "(set-logic ALL)\
             (declare-fun f (Bool) Int)\
             (declare-fun f (Bool) Real)\
             (assert (= ((as f Int) true) 2))\
             (assert (= ((as f Real) true) 2.5))\
             (check-sat)",
            Verdict::Sat,
        ),
        (
            "(set-logic ALL)\
             (assert (xor true false true))\
             (check-sat)",
            Verdict::Unsat,
        ),
        (
            "(set-logic ALL)\
             (assert (=> false false false))\
             (check-sat)",
            Verdict::Sat,
        ),
        (
            "(set-logic ALL)\
             (assert (not (= (to_real 2.5) 2.0)))\
             (check-sat)",
            Verdict::Unsat,
        ),
        (
            "(set-logic ALL)\
             (assert (not (< 1)))\
             (check-sat)",
            Verdict::Unsat,
        ),
        (
            "(define-fun f ((x Real)) Real (+ 1 x))(assert (not (= (f 1) 2)))(check-sat)",
            Verdict::Unsat,
        ),
        (
            "(assert (let ((true false)) true))(check-sat)",
            Verdict::Unsat,
        ),
        (
            "(assert (forall ((true Bool)) true))(check-sat)",
            Verdict::Unsat,
        ),
        (
            "(declare-const b Bool)(assert (forall ((b Bool)) (as b Bool)))(check-sat)",
            Verdict::Unsat,
        ),
        (
            "(define-fun f ((x Real)) Real x)(declare-fun f (Int) Real)(assert (= (f 1) 0))(check-sat)",
            Verdict::Unsat,
        ),
        (
            "(define-fun f ((x Real)) Bool true)(define-fun f ((x Int)) Bool false)(assert (f 1))(check-sat)",
            Verdict::Sat,
        ),
    ] {
        assert_eq!(
            check_smt(script, limit()).unwrap().verdict,
            expected,
            "{script}"
        );
    }
}

#[test]
fn rejects_ill_sorted_definitions_and_scoped_names() {
    for script in [
        "(set-logic HORN)(assert (= (! 3 :lblneg l) 3))",
        "(set-logic HORN)(assert (! true :lblneg 3))",
        "(assert (! true :no-pattern true))",
        "(assert (forall ((x Bool)) (! x :no-pattern missing)))",
        "(declare-fun p (Int) Bool)(assert (forall ((x Int)) (! true :no-pattern (p x) :pattern ((p x)))))",
        "(assert (as true Int))",
        "(declare-const |as| Bool)",
        "(push 1)(define-fun p () Bool false)(pop 1)(define-fun p () Bool false)",
        "(push 1)(define-fun f ((x Int)) Bool false)(pop 1)(declare-fun f (Int) Bool)",
        "(define-fun f () Int 2.5)",
        "(define-sort Bad (T) (Missing T))",
        "(declare-sort C 2)(declare-const x (C Bool))",
        "(declare-sort C 1)(declare-const x (C Bool))(declare-const y (C Int))(assert (= x y))",
        "(declare-const x Int)(declare-const x Real)(assert (= x 1))",
        "(push 2)(declare-const x Bool)(reset-assertions)(pop 1)(assert x)",
        "(declare-const x Bool)(reset)(assert x)",
        "(assert (forall ((x Bool)) (! x :named open)))",
        "(assert (distinct 2 2.0))",
        "(assert (let ((not false)) (not false)))",
        "(declare-const b Bool)(assert (let ((b 1)) (as b Bool)))",
        "(assert (! false :foo))",
        "(assert (forall ((x Int)) (! true :weight |12|)))",
        "(assert (forall ((x Int)) (! true :weight 0x10)))",
    ] {
        let mut manager = AstManager::new(limit());
        assert!(
            matches!(
                parse_smtlib(script, &mut manager, |_, _| Ok(())),
                Err(SmtError::Parse(_))
            ),
            "{script}"
        );
    }
}

#[test]
fn instantiates_outer_variables_used_only_in_a_pattern() {
    let script = "(declare-fun p (Int Int) Bool)\
                  (define-fun f ((a Int)) Bool (forall ((b Int)) (! true :pattern ((p a b)))))\
                  (assert (f 42))";
    let mut manager = AstManager::new(limit());
    let parsed = parse_smtlib(script, &mut manager, |_, _| Ok(())).unwrap();
    let data = manager.get_quantifier(parsed.assertions[0]).unwrap();
    let pattern_term = manager.get_arg(data.patterns[0], 0);
    assert_eq!(manager.to_string(pattern_term), "(p 42 (:var 0))");
}

#[test]
fn macro_substitution_matches_z3_for_negative_patterns() {
    let script = "(declare-fun p (Int Int) Bool)
                  (define-fun f ((a Int)) Bool (forall ((b Int)) (! true :no-pattern (p a b))))
                  (assert (f 42))
                  (assert (forall ((k Int)) (f k)))";
    let mut m = AstManager::new(limit());
    let parsed = parse_smtlib(script, &mut m, |_, _| Ok(())).unwrap();
    let data = m.get_quantifier(parsed.assertions[0]).unwrap();
    assert!(data.patterns.is_empty());
    assert!(data.no_patterns.is_empty());
    let outer = m.get_quantifier(parsed.assertions[1]).unwrap();
    let inner = m.get_quantifier(outer.body).unwrap();
    assert_eq!(m.to_string(inner.no_patterns[0]), "(p (:var 1) (:var 0))");
}

#[test]
fn declarations_and_annotations_match_z3_4_8_9() {
    for (input, expected) in [
        ("(declare-const true Bool)(assert (not true))", Verdict::Sat),
        (
            "(declare-fun + (Int Int) Int)(assert (not (= (+ 1 1) 2)))",
            Verdict::Sat,
        ),
        (
            "(define-fun = ((a Int) (b Int)) Bool false)(assert (= 0 0))",
            Verdict::Unsat,
        ),
        (
            "(declare-fun f (Int) Bool)(define-fun f ((x Int)) Int 0)(assert (distinct (f 0) 0))",
            Verdict::Unsat,
        ),
        (
            "(define-fun f ((x Int)) Bool true)(assert (not (f 2.5)))",
            Verdict::Sat,
        ),
        (
            "(define-fun f ((x Int)) Bool true)(assert (distinct (f 2.5) (f 2.1)))",
            Verdict::Unsat,
        ),
        (
            "(define-fun f ((x Int)) Bool true)(assert (not ((as f Int) 1)))",
            Verdict::Unsat,
        ),
        (
            "(push 1)(define-fun p () Bool false)(pop 1)(assert p)",
            Verdict::Sat,
        ),
        (
            "(push 1)(define-fun f ((x Int)) Bool false)(pop 1)(assert (f 0))(assert (not (f 0)))",
            Verdict::Unsat,
        ),
        ("(assert ((as not Int) (as true Bool)))", Verdict::Unsat),
        ("(assert (not ((as = Real) 0 0)))", Verdict::Unsat),
        (
            "(set-logic HORN)(assert (! false :lblneg l))",
            Verdict::Unsat,
        ),
        (
            "(set-logic HORN)(assert (! (not (! true :lblneg q)) :lblpos l))",
            Verdict::Unsat,
        ),
        (
            "(set-logic QF_LRA)(assert (! false :lblneg l))",
            Verdict::Sat,
        ),
        (
            "(set-logic QF_LRA)(declare-const p Bool)(declare-const q Bool)(assert (= p q))(assert (! p :lblpos l))(assert (not (! q :lblpos l)))",
            Verdict::Unsat,
        ),
        (
            "(set-logic QF_LRA)(declare-const p Bool)(declare-const q Bool)(assert (= p q))(assert (! p :lblpos l))(assert (not (! q :lblneg l)))",
            Verdict::Sat,
        ),
        (
            "(set-logic QF_LRA)(declare-const p Bool)(assert (! p :lblpos a))(assert (not (! p :lblpos b)))",
            Verdict::Sat,
        ),
        (
            "(set-logic QF_LRA)(declare-const x Real)(assert (! (< x 1) :lblneg l))(assert (>= x 1))",
            Verdict::Sat,
        ),
        (
            "(set-logic QF_FD)(assert (! false :lblneg l))",
            Verdict::Unknown,
        ),
        (
            "(set-logic QF_FD)(declare-const p Bool)(assert (! p :lblpos a))(assert (not (! p :lblpos a)))",
            Verdict::Unsat,
        ),
        (
            "(set-logic HORN)(assert (forall ((x Bool)) (! (= x x) :lblpos a :lblneg b)))",
            Verdict::Sat,
        ),
        (
            "(set-logic UFNIA)(declare-fun p (Int) Bool)(assert (forall ((x Int)) (! (= (p x) (p x)) :no-pattern (p x))))(assert false)",
            Verdict::Unsat,
        ),
        (
            "(set-logic AUFLIRA)(assert (exists ((x Real)) (! (distinct x x) :no-pattern x :no-pattern (+ x 1.0))))",
            Verdict::Unsat,
        ),
        (
            "(set-logic UFLRA)(declare-fun p (Real) Bool)(assert (exists ((x Real)) (! (or (p x) (not (p x))) :no-pattern (p x))))",
            Verdict::Sat,
        ),
        (
            "(set-logic UFNIA)(declare-fun p (Int) Bool)(assert (forall ((x Int)) (! (p x) :weight 4294967295)))(assert (not (p 0)))",
            Verdict::Unsat,
        ),
    ] {
        let script = format!("{input}(check-sat)");
        assert_eq!(
            check_smt(&script, limit()).unwrap().verdict,
            expected,
            "{script}"
        );
    }
}

#[test]
fn explicit_rlimits_decline_unmetered_annotations() {
    for script in [
        "(set-option :rlimit 175)(set-logic UFNIA)(declare-sort S 0)(declare-fun p (S) Bool)
         (declare-fun q (S) Bool)(declare-fun f (S) S)(declare-const a S)
         (assert (forall ((x S)) (! (p x) :no-pattern (p x))))(assert (not (p a)))(check-sat)",
        "(set-option :rlimit 10)(set-logic HORN)(assert (! false :lblneg l))(check-sat)",
        "(set-option :rlimit 3)(set-logic QF_LRA)(assert (! false :lblneg l))(check-sat)",
        "(set-option :rlimit 15)(set-logic QF_FD)(declare-const p Bool)(assert (! p :lblpos a))
         (assert (not (! p :lblpos a)))(check-sat)",
    ] {
        assert!(matches!(
            check_smt(script, limit()),
            Err(SmtError::Unsupported(_))
        ));
        let result = prove_smt::decide(script, &Limits::new(f64::INFINITY, None, None)).unwrap();
        assert_eq!(result.verdict, Verdict::Unknown);
        assert!(
            result
                .statistics
                .contains(&("stop", prove_decide::Statistic::Text("unsupported".into())))
        );
    }
}

#[test]
fn negative_pattern_search_replays_at_its_reported_step_budget() {
    let script = "(set-logic UFNIA)(declare-sort S 0)(declare-fun p (S) Bool)(declare-const a S)
                  (assert (forall ((x S)) (! (p x) :no-pattern (p x))))(assert (not (p a)))(check-sat)";
    let run = |cap| prove_smt::decide(script, &Limits::new(f64::INFINITY, cap, None)).unwrap();
    let unbounded = run(None);
    assert_eq!(unbounded.verdict, Verdict::Unsat);
    let steps = unbounded
        .statistics
        .iter()
        .find_map(|(name, stat)| match (name, stat) {
            (&"steps", prove_decide::Statistic::Count(count)) => Some(*count),
            _ => None,
        })
        .unwrap();
    assert_eq!(run(Some(steps)), unbounded);
    let stopped = run(Some(1));
    assert_eq!(stopped.verdict, Verdict::Unknown);
    assert!(
        stopped
            .statistics
            .contains(&("stop", prove_decide::Statistic::Text("steps".into())))
    );
}

#[test]
fn configured_qflra_labels_follow_tlapms_z3_flags() {
    let limits = Limits::new(f64::INFINITY, None, None);
    for (input, raw, configured) in [
        ("(assert (! false :lblneg l))", Verdict::Sat, Verdict::Unsat),
        ("(assert (! true :lblpos l))", Verdict::Sat, Verdict::Sat),
        (
            "(declare-const p Bool)(assert (! p :lblneg l))(assert (not p))",
            Verdict::Sat,
            Verdict::Unsat,
        ),
        (
            "(declare-const p Bool)(declare-const q Bool)(assert (= p q))(assert (! p :lblpos l))(assert (not (! q :lblneg l)))",
            Verdict::Sat,
            Verdict::Unsat,
        ),
        (
            "(declare-const x Real)(assert (! (< x 1) :lblpos l :named n))(assert (>= x 1))",
            Verdict::Sat,
            Verdict::Unsat,
        ),
        (
            "(declare-const p Bool)(assert (! p :named n :lblneg l))(assert (not n))",
            Verdict::Sat,
            Verdict::Unsat,
        ),
    ] {
        let script = format!("(set-logic QF_LRA){input}(check-sat)");
        assert_eq!(
            check_smt(&script, limit()).unwrap().verdict,
            raw,
            "{script}"
        );
        assert_eq!(
            prove_smt::decide(&script, &limits).unwrap().verdict,
            configured,
            "{script}"
        );
    }
}

#[test]
fn declines_labels_in_unported_tactics() {
    for logic in ["ALL", "QF_NRA", "UFLRA", "AUFLIRA"] {
        let script = format!("(set-logic {logic})(assert (! false :lblneg l))(check-sat)");
        assert!(
            matches!(check_smt(&script, limit()), Err(SmtError::Unsupported(_))),
            "{script}"
        );
    }
}

#[test]
fn horn_keeps_unregistered_predicates_behind_labels_out_of_the_solver() {
    let script =
        "(set-logic HORN)(declare-const p Bool)(assert (! p :lblpos l))(assert (not p))(check-sat)";
    let decision =
        prove_smt::core::solver::decide_smt(script, &Limits::new(f64::INFINITY, None, None))
            .unwrap();
    assert_eq!(decision.verdict, Verdict::Unknown);
}

#[test]
fn validates_a_trigger_with_shared_subterms() {
    let script = format!(
        "(declare-fun f (Int Int) Int)(assert (forall ((x Int)) (! true :pattern ((let ((t x)) {}t{})))))",
        "(let ((t (f t t))) ".repeat(64),
        ")".repeat(64),
    );
    let mut manager = AstManager::new(limit());
    let parsed = parse_smtlib(&script, &mut manager, |_, _| Ok(())).unwrap();
    assert_eq!(
        manager
            .get_quantifier(parsed.assertions[0])
            .unwrap()
            .patterns
            .len(),
        1
    );
}

#[test]
fn applies_the_selected_logic_to_the_first_raw_query() {
    use prove_decide::Verdict;
    use prove_smt::core::solver::check_smt;

    let input = "(set-logic QF_LIA)(declare-const x Int)(assert (< (* x x) 0))
                 (check-sat)(assert false)(check-sat)";
    assert_eq!(check_smt(input, limit()).unwrap().verdict, Verdict::Sat);

    let wider = "(echo \"(set-logic ALL)\")(set-logic QF_LIA)
                 (declare-const |with space| Int)";
    let linear = format!("{wider}(assert (< (+ |with space| 1) |with space|))(check-sat)");
    assert_eq!(check_smt(&linear, limit()).unwrap().verdict, Verdict::Unsat);
    let nonlinear = format!("{wider}(assert (< (* |with space| |with space|) 0))(check-sat)");
    assert_eq!(
        check_smt(&nonlinear, limit()).unwrap().verdict,
        Verdict::Sat
    );
}

#[test]
fn validates_declarations_before_expanding_terms_in_the_raw_parser() {
    use prove_decide::Verdict;
    use prove_smt::core::solver::check_smt;

    let script = "(set-logic QF_LIA)(declare-fun |outside logic| (Int) Bool)
                  (assert (let ((unused (|outside logic| 0))) false))(check-sat)";
    assert!(matches!(
        check_smt(script, limit()),
        Err(SmtError::Unsupported(_))
    ));

    let script = "(set-logic AUFLIRA)(echo \"linear\")(declare-const r Real)
                  (assert (distinct (* r (- 2)) (* r (- 2))))(check-sat)";
    assert_eq!(check_smt(script, limit()).unwrap().verdict, Verdict::Sat);
}

#[test]
fn checks_a_difference_constraint_in_a_raw_query() {
    use prove_decide::Verdict;
    use prove_smt::core::solver::check_smt;

    let script = "(set-logic QF_IDL)(declare-const x Int)(declare-const y Int)
                  (assert (<= (- x y) 0))(assert (< y x))(check-sat)";
    assert_eq!(check_smt(script, limit()).unwrap().verdict, Verdict::Unsat);
}

#[test]
fn finite_domain_proofs_use_the_default_tactic() {
    use prove_smt::core::solver::check_smt;

    let bounds = "(declare-const x Int)(assert (> x 0))(check-sat)";
    for (setup, expected) in [
        (
            "(set-option :produce-proofs true)(set-logic QF_FD)",
            Verdict::Sat,
        ),
        (
            "(set-logic QF_FD)(set-option :produce-proofs true)",
            Verdict::Sat,
        ),
        (
            "(set-option :produce-proofs true)(reset)(set-logic QF_FD)",
            Verdict::Sat,
        ),
        (
            "(set-option :produce-proofs false)(set-logic QF_FD)",
            Verdict::Unknown,
        ),
        (
            "(set-logic QF_FD)(declare-const y Int)(set-option :produce-proofs true)",
            Verdict::Unknown,
        ),
    ] {
        assert_eq!(
            check_smt(&format!("{setup}{bounds}"), limit())
                .unwrap()
                .verdict,
            expected
        );
    }
}
