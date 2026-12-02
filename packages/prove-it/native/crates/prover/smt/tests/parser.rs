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
            .join("../../../../tests/fixtures/smt")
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
    let table = include_str!("tables/parser.txt");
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
fn declines_labels_and_redefinitions_of_popped_macros() {
    for script in [
        "(assert (! false :lblpos l))(check-sat)",
        "(push 1)(define-fun p () Bool false)(pop 1)(define-fun p () Bool false)(assert p)(check-sat)",
    ] {
        assert!(
            matches!(check_smt(script, limit()), Err(SmtError::Unsupported(_))),
            "{script}"
        );
    }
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
    assert!(matches!(
        check_smt(&nonlinear, limit()),
        Err(SmtError::Unsupported(_))
    ));
}

#[test]
fn validates_declarations_before_expanding_terms_in_the_raw_parser() {
    use prove_smt::core::solver::check_smt;

    let script = "(set-logic QF_LIA)(declare-fun |outside logic| (Int) Bool)
                  (assert (let ((unused (|outside logic| 0))) false))(check-sat)";
    assert!(matches!(
        check_smt(script, limit()),
        Err(SmtError::Unsupported(_))
    ));

    let script = "(set-logic AUFLIRA)(echo \"linear\")(declare-const r Real)
                  (assert (distinct (* r (- 2)) (* r (- 2))))(check-sat)";
    assert!(matches!(
        check_smt(script, limit()),
        Err(SmtError::Unsupported(_))
    ));
}

#[test]
fn checks_a_difference_constraint_in_a_raw_query() {
    use prove_decide::Verdict;
    use prove_smt::core::solver::check_smt;

    let script = "(set-logic QF_IDL)(declare-const x Int)(declare-const y Int)
                  (assert (<= (- x y) 0))(assert (< y x))(check-sat)";
    assert_eq!(check_smt(script, limit()).unwrap().verdict, Verdict::Unsat);
}
