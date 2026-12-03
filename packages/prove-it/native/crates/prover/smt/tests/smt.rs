//! The deleted `tests/unit/smt.test.ts`, case for case, on `decide` and `check_smt`: each test
//! asserts what the TypeScript test asserted, on the same inputs under `tests/fixtures/smt`.
//!
//! The TypeScript gave each decision 5 seconds; these give none and a step limit far above what
//! any case takes, so that they are deterministic. Each runs on a thread with the stack the binding
//! gives a decision.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use prove_decide::{Cancel, DecideError, Decision, Limits, Statistic, Verdict};
use prove_smt::core::script_subset::check_script;
use prove_smt::core::solver::check_smt;
use prove_smt::util::error::SmtError;
use prove_smt::util::rlimit::{ResourceLimit, StopReason};

const STEP_LIMIT: u64 = 50_000_000;
/// The step limit `tests/tables/decide.txt` was recorded under.
const REFERENCE_STEP_LIMIT: u64 = 5_000_000;
const DECIDE_STACK_BYTES: usize = 256 * 1024 * 1024;

struct Recorded {
    name: String,
    z3: String,
    source: String,
}

fn get_directory() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../tests/fixtures/smt")
}

fn read(name: &str) -> String {
    fs::read_to_string(get_directory().join(name)).expect("a fixture")
}

/// The string value of `"key": "value"` on a line of verdicts.json.
fn get_value<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let rest = line.trim().strip_prefix(&format!("\"{key}\": \""))?;
    rest.trim_end_matches(',').strip_suffix('"')
}

/// verdicts.json: each fixture with Z3's verdict and the source of the problem.
fn get_verdicts() -> Vec<Recorded> {
    let text = read("verdicts.json");
    let mut verdicts: Vec<Recorded> = Vec::new();
    for line in text.lines() {
        if let Some(name) = line.trim().strip_suffix("\": {") {
            verdicts.push(Recorded {
                name: name.trim_start_matches('"').into(),
                z3: String::new(),
                source: String::new(),
            });
        } else if let Some(recorded) = verdicts.last_mut() {
            if let Some(z3) = get_value(line, "z3") {
                recorded.z3 = z3.into();
            } else if let Some(source) = get_value(line, "source") {
                recorded.source = source.into();
            }
        }
    }
    assert_eq!(verdicts.len(), 45);
    verdicts
}

fn get_recorded(z3: &str) -> Vec<Recorded> {
    get_verdicts()
        .into_iter()
        .filter(|recorded| recorded.z3 == z3)
        .collect()
}

fn on_deep_stack<T: Send>(run: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(DECIDE_STACK_BYTES)
            .spawn_scoped(scope, run)
            .expect("a thread")
            .join()
            .expect("no panic")
    })
}

fn decide_with(text: &str, cancel: Option<Cancel>) -> Result<Decision, DecideError> {
    on_deep_stack(|| prove_smt::decide(text, &Limits::new(f64::INFINITY, Some(STEP_LIMIT), cancel)))
}

/// The verdict of the solver itself, past the subset of SMT-LIB that `decide` takes: these cases
/// are the TypeScript's, written in more of SMT-LIB than tlapm's encoder. A parse error is the
/// prover's error, as `decide` makes it.
fn decide(text: &str) -> Result<Verdict, DecideError> {
    on_deep_stack(|| {
        let limits = Limits::new(f64::INFINITY, Some(STEP_LIMIT), None);
        match check_smt(text, ResourceLimit::new(&limits)) {
            Ok(check) => Ok(check.verdict),
            Err(SmtError::Parse(message)) => Err(DecideError::Prover(message)),
            Err(SmtError::Canceled | SmtError::Unsupported(_)) => Ok(Verdict::Unknown),
            Err(error) => Err(DecideError::Declined(error.to_string())),
        }
    })
}

// (g x) is f applied depth times to x, and (g 0) is not: unsat after one instance.
fn get_deep_problem(depth: usize) -> String {
    let nest = |term: &str| format!("{}{term}{}", "(f ".repeat(depth), ")".repeat(depth));
    [
        "(declare-fun f (Int) Int)".into(),
        "(declare-fun g (Int) Int)".into(),
        format!(
            "(assert (forall ((x Int)) (! (= (g x) {}) :pattern ((g x)))))",
            nest("x")
        ),
        format!("(assert (not (= (g 0) {})))", nest("0")),
        "(check-sat)".into(),
    ]
    .join("\n")
}

fn decide_lines(lines: &[&str]) -> Result<Verdict, DecideError> {
    decide(&[lines, &["(check-sat)"]].concat().join("\n"))
}

// decideSmt proves what Z3 proves.
#[test]
fn proves_what_z3_proves() {
    for recorded in get_recorded("unsat") {
        assert_eq!(
            decide_with(&read(&recorded.name), None).map(|decision| decision.verdict),
            Ok(Verdict::Unsat),
            "proves {}",
            recorded.source
        );
    }
}

// decideSmt never proves what Z3 refutes.
#[test]
fn does_not_prove_what_z3_refutes() {
    for recorded in get_recorded("sat") {
        let verdict = decide_with(&read(&recorded.name), None).map(|decision| decision.verdict);
        assert!(verdict.is_ok(), "{}: {verdict:?}", recorded.source);
        assert_ne!(
            verdict,
            Ok(Verdict::Unsat),
            "does not prove {}",
            recorded.source
        );
    }
}

#[test]
fn answers_the_same_way_with_the_same_instances_when_run_twice() {
    let text = read("Barriers-63.smt");
    let check = || {
        on_deep_stack(|| {
            let limits = Limits::new(f64::INFINITY, Some(STEP_LIMIT), None);
            check_smt(&text, ResourceLimit::new(&limits))
        })
    };
    let first = check();
    let second = check();
    let first = first.expect("a check");
    assert!(first.num_instances > 0);
    assert_eq!(second, Ok(first));
}

#[test]
fn gives_up_when_the_signal_aborts() {
    let cancel: Cancel = Arc::new(|| true);
    let decision = decide_with(&read("Barriers-63.smt"), Some(cancel));
    assert_eq!(
        decision.map(|decision| decision.verdict),
        Ok(Verdict::Unknown)
    );
}

#[test]
fn proves_a_problem_whose_terms_are_nested_thousands_deep() {
    assert_eq!(decide(&get_deep_problem(2500)), Ok(Verdict::Unsat));
}

#[test]
fn answers_instead_of_throwing_when_a_recursion_exhausts_the_stack() {
    let verdict = decide(&get_deep_problem(20000));
    assert!(
        [Ok(Verdict::Unsat), Ok(Verdict::Unknown)].contains(&verdict),
        "{verdict:?}"
    );
}

// Doubles round 2^53 + 1 to 2^53 and 2^54 + 3 to 2^54 + 4, which flips each verdict.
#[test]
fn tells_apart_numerals_past_2_53() {
    let problem = [
        "(declare-fun x () Int)",
        "(assert (= x 9007199254740993))",
        "(assert (not (= x 9007199254740992)))",
        "(check-sat)",
    ]
    .join("\n");
    assert_eq!(decide(&problem), Ok(Verdict::Sat));
}

#[test]
fn computes_exactly_with_numerals_past_2_53() {
    let problems = [
        "(assert (= (* 2 x) 18014398509481987))",
        "(assert (= x 1180591620717411303424))\n(assert (not (= (div (- 1180591620717411303425) x) (- 2))))",
    ]
    .map(|assertions| format!("(declare-fun x () Int)\n{assertions}\n(check-sat)\n"));
    for problem in problems {
        assert_eq!(decide(&problem), Ok(Verdict::Unsat));
    }
}

// Z3: unsat. The 2 of (* 2 a) is nested in a sum before the equality needs it as a term.
#[test]
fn relates_a_numeral_to_the_arithmetic_once_a_product_has_used_it() {
    let problem = [
        "(declare-fun a () Int)",
        "(declare-fun b () Int)",
        "(assert (= (+ a b) 7))",
        "(assert (= (+ (* 2 a) (* (- 3) b)) 2))",
        "(check-sat)",
    ]
    .join("\n");
    assert_eq!(decide(&problem), Ok(Verdict::Unsat));
}

// Z3 answers both without the smt tactic, since the preprocessing decides them.
#[test]
fn decides_a_problem_that_the_preprocessing_reduces_to_false_or_to_nothing() {
    let decide_assertion = |assertion: &str| {
        decide(&format!(
            "(declare-fun x () Int)\n(assert {assertion})\n(check-sat)\n"
        ))
    };
    assert_eq!(decide_assertion("(> x x)"), Ok(Verdict::Unsat));
    assert_eq!(decide_assertion("(= x x)"), Ok(Verdict::Sat));
}

#[test]
fn rejects_an_ill_sorted_application() {
    assert_eq!(
        decide("(declare-fun p (Int) Bool)\n(assert (p true))\n(check-sat)\n"),
        Err(DecideError::Prover("ill-sorted application of p".into()))
    );
}

// decideSmt on real arithmetic: each verdict is Z3's on the same problem.

#[test]
fn finds_a_real_strictly_between_0_and_1() {
    assert_eq!(
        decide_lines(&[
            "(declare-fun x () Real)",
            "(assert (< 0.0 x))",
            "(assert (< x 1.0))",
        ]),
        Ok(Verdict::Sat)
    );
}

#[test]
fn finds_no_integer_strictly_between_0_and_1() {
    assert_eq!(
        decide_lines(&[
            "(declare-fun x () Int)",
            "(assert (< 0 x))",
            "(assert (< x 1))",
        ]),
        Ok(Verdict::Unsat)
    );
}

#[test]
fn solves_x_plus_y_is_1_and_x_minus_y_is_0_with_x_one_half() {
    let lines = [
        "(declare-fun x () Real)",
        "(declare-fun y () Real)",
        "(assert (= (+ x y) 1.0))",
        "(assert (= (- x y) 0.0))",
    ];
    assert_eq!(decide_lines(&lines), Ok(Verdict::Sat));
    assert_eq!(
        decide_lines(&[&lines[..], &["(assert (not (= x (/ 1 2))))"]].concat()),
        Ok(Verdict::Unsat)
    );
}

#[test]
fn rounds_to_int_down() {
    let lines = ["(declare-fun x () Real)", "(assert (= (to_int x) 2))"];
    assert_eq!(
        decide_lines(&[&lines[..], &["(assert (< x 2.0))"]].concat()),
        Ok(Verdict::Unsat)
    );
    assert_eq!(
        decide_lines(&[&lines[..], &["(assert (> x 2.5))", "(assert (< x 3.0))"]].concat()),
        Ok(Verdict::Sat)
    );
    assert_eq!(
        decide_lines(&["(assert (not (= (to_int (- 1.5)) (- 2))))"]),
        Ok(Verdict::Unsat)
    );
}

#[test]
fn decides_is_int() {
    let lines = [
        "(declare-fun x () Real)",
        "(assert (< 1.0 x))",
        "(assert (< x 2.0))",
    ];
    assert_eq!(
        decide_lines(&[&lines[..], &["(assert (is_int x))"]].concat()),
        Ok(Verdict::Unsat)
    );
    assert_eq!(
        decide_lines(&[&lines[..], &["(assert (not (is_int x)))"]].concat()),
        Ok(Verdict::Sat)
    );
    assert_eq!(
        decide_lines(&[
            "(declare-fun x () Real)",
            "(assert (> (* 3.0 x) 1.0))",
            "(assert (< (* 3.0 x) 2.0))",
            "(assert (is_int x))",
        ]),
        Ok(Verdict::Unsat)
    );
}

#[test]
fn keeps_strict_bounds_strict() {
    let lines = ["(declare-fun x () Real)", "(assert (> (+ x 0.1) 0.3))"];
    assert_eq!(
        decide_lines(&[&lines[..], &["(assert (<= (* 10.0 x) 2.0))"]].concat()),
        Ok(Verdict::Unsat)
    );
    assert_eq!(
        decide_lines(&[&lines[..], &["(assert (<= (* 10.0 x) 2.5))"]].concat()),
        Ok(Verdict::Sat)
    );
}

#[test]
fn refutes_an_infeasible_linear_system() {
    assert_eq!(
        decide_lines(&[
            "(declare-fun a () Real)",
            "(declare-fun b () Real)",
            "(assert (= (+ (* 3.0 a) (* 2.0 b)) 7.0))",
            "(assert (= (- (* 6.0 a) (* 4.0 b)) 2.0))",
            "(assert (< a 1.0))",
        ]),
        Ok(Verdict::Unsat)
    );
}

#[test]
fn coerces_int_terms_of_real_positions() {
    assert_eq!(
        decide_lines(&[
            "(declare-fun i () Int)",
            "(declare-fun y () Real)",
            "(assert (= (+ i y) 2.5))",
            "(assert (= y 0.25))",
        ]),
        Ok(Verdict::Unsat)
    );
}

#[test]
fn finds_a_model_of_a_nonlinear_real_problem() {
    assert_eq!(
        decide_lines(&[
            "(declare-fun x () Real)",
            "(declare-fun y () Real)",
            "(assert (= (* x y) 2.0))",
        ]),
        Ok(Verdict::Sat)
    );
}

#[test]
fn finds_no_integer_x_with_x_times_x_plus_1_below_0() {
    assert_eq!(
        decide_lines(&[
            "(declare-fun x () Int)",
            "(assert (not (>= (* x (+ x 1)) 0)))",
        ]),
        Ok(Verdict::Unsat)
    );
}

#[test]
fn finds_a_real_x_with_x_times_x_plus_1_below_0() {
    assert_eq!(
        decide_lines(&[
            "(declare-fun x () Real)",
            "(assert (not (>= (* x (+ x 1.0)) 0.0)))",
        ]),
        Ok(Verdict::Sat)
    );
}

#[test]
fn resolves_parametric_sorts_and_scoped_aliases_as_z3_does() {
    let cases = [
        (
            "(declare-sort Pair 2)(define-sort Flip (X Y) (Pair Y X))\
             (define-sort Box (T) (Flip T Bool))(declare-const p (Box Int))\
             (declare-fun pred ((Pair Bool Int)) Bool)(assert (pred p))(assert (not (pred p)))",
            Verdict::Unsat,
        ),
        (
            "(define-sort Identity (X) X)(declare-sort X 0)(declare-const a (Identity Bool))\
             (assert a)(assert (not a))",
            Verdict::Unsat,
        ),
        (
            "(declare-sort D 0)(define-sort F (D) D)(declare-const d (F Bool))\
             (declare-fun pred (D) Bool)(assert (pred d))(assert (not (pred d)))",
            Verdict::Unsat,
        ),
        (
            "(declare-sort Box 1)(push 1)(define-sort T () (Box Bool))(declare-const a T)\
             (assert false)(pop 1)(define-sort T () (Box Int))(declare-const b T)\
             (declare-fun pred ((Box Int)) Bool)(assert (pred b))",
            Verdict::Sat,
        ),
    ];
    for (commands, expected) in cases {
        let input = format!("(set-logic ALL){commands}(check-sat)");
        let decision = decide_with(&input, None).unwrap();
        assert_eq!(decision.verdict, expected, "{input}");
        assert!(
            !decision
                .statistics
                .iter()
                .any(|(key, _)| *key == prove_smt::SMT_PARSER_ERRORS)
        );
    }
    for commands in [
        "(declare-sort Pair 2)(declare-const a (Pair Int Bool))(declare-const b (Pair Bool Int))\
         (assert (= a b))",
        "(declare-sort Pair 2)(define-sort T (X) (Pair X))(assert false)",
        "(set-logic QF_NRA)(define-sort K () Int)(assert false)",
        "(declare-sort Array 2)(assert false)",
    ] {
        assert!(
            check_script(&format!("{commands}(check-sat)")).is_err(),
            "{commands}"
        );
    }
}

#[test]
fn matches_z3_on_integral_and_irrational_square_roots() {
    use Verdict::{Sat, Unsat};
    for (bound, real, int) in [
        ("(- 1)", Unsat, Unsat),
        ("0", Sat, Sat),
        ("1", Sat, Sat),
        ("2", Sat, Unsat),
        ("3", Sat, Unsat),
        ("4", Sat, Sat),
    ] {
        for (sort, expected) in [("Real", real), ("Int", int)] {
            let input = format!("(declare-const x {sort})(assert (= (* x x) {bound}))(check-sat)");
            assert_eq!(decide(&input), Ok(expected), "{input}");
        }
    }
}

#[test]
fn refutes_a_negative_square() {
    assert_eq!(
        decide_lines(&["(declare-fun x () Real)", "(assert (< (* x x) 0.0))"]),
        Ok(Verdict::Unsat)
    );
}

#[test]
fn refutes_a_factorization_of_a_prime() {
    assert_eq!(
        decide_lines(&[
            "(declare-fun x () Int)",
            "(declare-fun y () Int)",
            "(assert (= (* x y) 7))",
            "(assert (> x 1))",
            "(assert (> y 1))",
        ]),
        Ok(Verdict::Unsat)
    );
}

/// The verdict and the statistics as `tests/tables/decide.txt` holds them.
fn get_decision_text(decision: &Decision) -> String {
    let statistics = decision.statistics.iter().map(|entry| match &entry.1 {
        Statistic::Count(count) => format!(" {}={count}", entry.0),
        Statistic::Text(text) => format!(" {}={text}", entry.0),
    });
    format!(
        "{}{}",
        decision.verdict.name(),
        statistics.collect::<String>()
    )
}

// The decider differential in miniature: `tests/tables/decide.txt` holds the verdict and statistics
// the TypeScript decideSmt gave on every fixture under the same step limit and no deadline, before
// it was deleted. Nothing rewrites it. The port answers each with the same verdict and the same
// statistics: the same search, step for step.
#[test]
fn decides_every_fixture_as_recorded() {
    let table =
        fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/tables/decide.txt"))
            .expect("the table");
    let mut count = 0;
    for line in table.lines() {
        let (name, expected) = line.split_once(' ').expect("a fixture and its decision");
        let decision = on_deep_stack(|| {
            prove_smt::decide(
                &read(name),
                &Limits::new(f64::INFINITY, Some(REFERENCE_STEP_LIMIT), None),
            )
        })
        .map(|decision| get_decision_text(&decision));
        assert_eq!(decision, Ok(expected.into()), "{name}");
        count += 1;
    }
    assert_eq!(count, 45);
}

// smt/c0119d516427b279 of the decider corpus, reduced: MBQI's models interpret div0 and mod0,
// builtin declarations without a reference count in the TypeScript, so each model that releases
// one deletes it and frees its small id, which moves the small ids later declarations get, and so
// the models and the search. decideSmt gives this under the same step limit (with nlsat's steps
// counted, #262).
#[test]
fn releases_a_builtin_declaration_of_a_model_as_the_typescript_does() {
    let text = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/inputs/builtin-decl-release.smt"),
    )
    .expect("the input");
    let decision =
        on_deep_stack(|| prove_smt::decide(&text, &Limits::new(f64::INFINITY, Some(20_000), None)))
            .map(|decision| get_decision_text(&decision));
    assert_eq!(
        decision,
        Ok("unknown instances=11 steps=20007 stop=steps".into())
    );
}

/// Inputs outside the validated fragment, including malformed and ambiguous commands.
const UNSUPPORTED_SCRIPTS: &[&str] = &[
    r"(declare-const i Int)(declare-fun p (Int) Bool)(assert (! (p i) :named a))(assert (forall ((z Int)) (! (=> a (p z)) :pattern (a))))(assert (not (p 7)))(check-sat)",
    r"(declare-const x Bool)(assert (! x :named a))(assert (not (a)))(check-sat)",
    r"(declare-const x Bool)(assert (! (not x) :foo))(assert x)(check-sat)",
    r"(declare-const x Bool)(assert (! x :named a :foo))(assert (not a))(check-sat)",
    r"(declare-const i Int)(declare-fun f (Int) Int)(assert (forall ((z Int)) (! (> (f z) 0) :pattern (! (f i) :named a))))(assert (< a 0))(check-sat)",
    r"(declare-const x Bool)(assert (! (not x) :named -1))(assert x)(check-sat)",
    r"(declare-fun p (Int) Bool)(assert (forall ((z Int)) (! (p z) :qid 1)))(assert (not (p 0)))(check-sat)",
    r"(declare-fun p (Int) Bool)(assert (forall ((z Int)) (! (p z) :skolemid (a b))))(assert (not (p 0)))(check-sat)",
    r"(declare-fun p (Int) Bool)(assert (forall ((z Int)) (! (p z) :weight 2.0)))(assert (not (p 0)))(check-sat)",
    r"(declare-fun p (Int) Bool)(assert (forall ((z Int)) (! (p z) :no-pattern ((p z)))))(assert (not (p 0)))(check-sat)",
    r"(declare-fun p (Int) Bool)(assert (forall ((z Int)) (! (p z) :pattern ((p z)) :no-pattern (p z))))(assert (not (p 0)))(check-sat)",
    r"(declare-const x Bool)(assert (! (not x) :a:b n))(assert x)(check-sat)",
    r"(declare-const x Bool)(assert (! (not x) :lblpos :named))(assert x)(check-sat)",
    r"(declare-const x Bool)(assert (! x :named false))(assert false)(check-sat)",
    r"(declare-const x Bool)(assert (let ((false x)) false))(check-sat)",
    r"(declare-const i Int)(assert (! (> i 0) :named <))(assert (< i 0))(check-sat)",
    r"(declare-const |as| Bool)(assert |as|)(assert (not |as|))(check-sat)",
    r"(declare-fun _ (Int) Bool)(assert (_ 1))(assert (not (_ 1)))(check-sat)",
    r"(declare-const x Bool)(assert (let ((123 x)) (not x)))(assert x)(check-sat)",
    r"(declare-const a'b Bool)(assert a'b)(assert (not a'b))(check-sat)",
    r"(declare-const x Bool)(assert (not x) {)(assert x)(check-sat)",
    r"(declare-const x Bool)(assert (not x) #)(assert x)(check-sat)",
    r"(declare-const z Bool {)(assert z)(assert (not z))(check-sat)",
    r"(declare-const x Bool)(assert (! x :named a) {)(assert (not a))(check-sat)",
    r"(')(assert false)(check-sat)",
    r"(declare-const x Bool)(assert x)(foo ({) ) (assert (not x))(check-sat)",
    r"(declare-const x Bool)(assert x)(foo (#) ) (assert (not x))(check-sat)",
    r"(set-logic UFNIA zz)(declare-const r Real)(assert (> r 0.0))(assert (< r 0.0))(check-sat)",
    r"(declare-const i Int)(assert (< i -1))(assert (> i -3))(assert (not (= i -2)))(check-sat)",
    r"(declare-fun p (Int) Bool)(assert (forall ((z Int)) (! (p z) :pattern ((p z)) :qid |\|| :skolemid |\||)))(assert (not (p 0)))(check-sat)",
    r"(declare-const |a\|b| Bool)(assert |a\|b|)(assert (not |a\|b|))(check-sat)",
    r"(declare-fun p (Int) Bool)(assert (forall ((true Int)) (p true)))(assert (not (p 0)))(check-sat)",
    r"(declare-const x Bool)(assert (! x :named |false|))(assert (not |false|))(check-sat)",
    r"(declare-const x Bool)(assert (! x :named |+|))(assert (not |+|))(check-sat)",
    r"(declare-const x Bool)(assert (iff x (not x)))(check-sat)",
    r"(declare-const x Bool)(assert (implies x (not x)))(assert x)(check-sat)",
    r"(declare-const c Int)(declare-const c Bool)(assert (and (as c Bool) (not (as c Bool))))(check-sat)",
    r"(declare-fun g ((Int)) Int)(assert (not (= (g 1) (g 1))))(check-sat)",
    r"(simplify true)(set-logic UFNIA)(declare-const r Real)(assert (> r 0.0))(assert (< r 0.0))(check-sat)",
    r"(declare-const x Bool)(assert x)(check-sat)(exit 1)(assert false)(check-sat)",
    r#"(declare-const x Bool)(assert x)(check-sat)(echo "unsat")"#,
    r"(declare-fun a (Int) Bool)(declare-const i Int)(assert (let ((c a)) (< i 1)))(assert (> i 1))(check-sat)",
    r"(declare-const true Bool)(assert false)(check-sat)",
    r"(declare-fun f (Int) Int)(declare-fun f (Int) Bool)(assert false)(check-sat)",
    r"(declare-const x Bool)(assert x)(check-sat)(assert (not x))(check-sat)",
    r"(assert (and))(assert false)(check-sat)",
];

/// Scripts inside the commands and symbols the encoder writes on which Z3 4.8.9 reports an error or
/// a warning, drops what it couldn't read and answers (independent break-it round on the subset):
/// a :named name that names something else, a bound name that is `true` or applied, a pattern Z3
/// drops, and an ill-sorted term. The port declines each, never answering where Z3 read otherwise.
const MISREAD_BY_Z3: [&str; 17] = [
    "(declare-fun smt__p () Bool)(assert (! smt__p :named |a|))(assert (! (not smt__p) :named |a|))",
    "(declare-fun smt__p () Bool)(assert (! smt__p :named |smt__p|))(assert (not smt__p))",
    "(declare-fun smt__p () Bool)(assert (! smt__p :named |smt__q|))(declare-fun smt__q () Int)(assert (= smt__q 5))(assert (= smt__q 6))",
    "(declare-fun smt__q () Bool)(assert (! smt__q :named |not|))(assert (not smt__q))",
    "(assert (exists ((true Bool)) (not true)))",
    "(assert (exists ((false Bool)) false))",
    "(assert (forall ((true Bool)) true))",
    "(declare-fun smt__f (Int) Int)(assert (forall ((smt__f Int)) (= (smt__f 1) 0)))(assert (= (smt__f 1) 1))",
    "(declare-fun smt__f (Int) Int)(assert (forall ((smt__x Int)) (! (= (smt__f smt__x) 0) :pattern ((forall ((smt__y Int)) (= smt__y smt__x))))))(assert (= (smt__f 1) 1))",
    "(declare-fun smt__f (Int) Int)(assert (forall ((smt__x Int)) (! (= (smt__f smt__x) 0) :pattern ((smt__f smt__x) smt__x))))(assert (= (smt__f 1) 1))",
    "(declare-fun smt__f (Int) Int)(assert (forall ((smt__x Int)) (! (= (smt__f smt__x) 0) :pattern ((+ smt__x 1)))))(assert (= (smt__f 1) 1))",
    "(declare-fun smt__f (Int Int) Int)(assert (forall ((smt__x Int) (smt__y Int)) (! (= (smt__f smt__x smt__y) 0) :pattern ((smt__f smt__x 1)))))(assert (= (smt__f 1 2) 1))",
    "(declare-fun smt__f (Int) Int)(assert (forall ((smt__y Int)) (forall ((smt__x Int)) (! (= (smt__f smt__x) smt__y) :pattern ((smt__f smt__y))))))(assert (= (smt__f 1) 1))",
    "(declare-fun smt__p () Bool)(declare-fun smt__i () Int)(assert (= smt__p smt__i))(assert (not smt__p))",
    "(declare-fun smt__i () Int)(assert (and smt__i true))",
    "(declare-fun smt__i () Int)(assert (+ smt__i 1))",
    "(declare-fun smt__p (Int) Bool)(assert (= (let ((smt__x true) (smt__y false)) smt__x) (smt__p true)))",
];

#[test]
fn declines_what_z3_reads_otherwise() {
    for body in MISREAD_BY_Z3 {
        let script = format!("(set-logic UFNIA)(declare-sort Idv 0){body}(check-sat)");
        let decision = decide_with(&script, None).map(|decision| get_decision_text(&decision));
        assert_eq!(
            decision,
            Ok("unknown stop=unsupported steps=0".into()),
            "{script}"
        );
    }
}

// Z3 stops at the rlimit a script sets, in the units the port counts as steps: one step is too few
// to refute even a contradiction, and Z3 4.8.9 answers unknown.
#[test]
fn stops_at_the_rlimit() {
    let script = "(set-option :rlimit 1)(set-logic UFNIA)(declare-sort Idv 0)\
                  (declare-fun smt__p () Bool)(assert smt__p)(assert (not smt__p))(check-sat)";
    let decision = decide_with(script, None).map(|decision| get_decision_text(&decision));
    assert_eq!(decision, Ok("unknown steps=3 stop=steps".into()));
}

#[test]
fn declines_unvalidated_scripts() {
    for script in UNSUPPORTED_SCRIPTS {
        let decision = decide_with(script, None).map(|decision| get_decision_text(&decision));
        assert_eq!(
            decision,
            Ok("unknown stop=unsupported steps=0".into()),
            "{script}"
        );
    }
}

#[test]
fn decides_standard_scripts_as_z3_does() {
    for (script, expected) in [
        (
            r"(set-logic QF_UF)(declare-const x Bool)(assert x)(assert (not x))(check-sat)",
            Verdict::Unsat,
        ),
        (
            r"(set-logic UFNIA)(declare-fun smt__i () Int)(assert (let ((smt__n0 (+ smt__i 1))) (let ((smt__n1 (* smt__n0 smt__n0))) (< smt__n1 0))))(check-sat)",
            Verdict::Unsat,
        ),
        (
            r"(set-logic UFNIA)(declare-fun smt__a () Int)(declare-fun smt__b () Int)(declare-fun smt__c () Int)(assert (= smt__a smt__b smt__c))(assert (not (= smt__a smt__c)))(check-sat)",
            Verdict::Unsat,
        ),
        (
            "(set-info :smt-lib-version 2.6)(set-info :source |line one\nline two|)(set-logic QF_NRA)(declare-const x Real)(assert (< (* x x) 0))(check-sat)",
            Verdict::Unsat,
        ),
        (
            "(set-logic QF_NRA)(declare-const x Real)(assert (= (* x x) 2))(check-sat)",
            Verdict::Sat,
        ),
        (
            "(set-logic QF_NIA)(declare-const x Int)(assert (= (* x x) 2))(check-sat)",
            Verdict::Unsat,
        ),
        (
            "(set-logic QF_LRA)(declare-const x Real)(assert (let ((a (+ x 0.5))) (and (> a 1.0) (< a 2.0))))(check-sat)",
            Verdict::Sat,
        ),
        (
            "(set-logic ALL)(declare-fun f (Real) Bool)(assert (let ((x 1)) (and (f x) (not (f x)))))(check-sat)",
            Verdict::Unsat,
        ),
        (
            "(set-logic ALL)(declare-fun f (Int) Bool)(assert (let ((x 0.5)) (and (f x) (not (f x)))))(check-sat)",
            Verdict::Unsat,
        ),
        (
            "(set-logic UF)(declare-sort Person 0)(define-sort P () Person)(declare-const a P)(declare-fun f (Person) Bool)(assert (forall ((p P)) (! (f p) :pattern ((f p)) :qid coverage :weight 2)))(assert (not (f a)))(check-sat)",
            Verdict::Unsat,
        ),
    ] {
        let decision = decide_with(script, None).expect(script);
        assert_eq!(decision.verdict, expected, "{script}");
        assert!(
            decision
                .statistics
                .iter()
                .all(|(key, _)| *key != prove_smt::SMT_PARSER_ERRORS),
            "{script}"
        );
    }
}

#[test]
fn distinguishes_builtin_sorts_and_checks_mixed_distinct() {
    for script in [
        "(set-logic ALL)(assert (distinct 0 0.0))(check-sat)",
        "(set-logic ALL)(declare-sort Set 0)(declare-const a Set)(assert (distinct a a))(check-sat)",
        "(set-logic ALL)(declare-sort RegEx 0)(declare-const a RegEx)(assert (distinct a a))(check-sat)",
    ] {
        assert_eq!(
            decide_with(script, None).unwrap().verdict,
            Verdict::Unknown,
            "{script}"
        );
    }
    let script = "(set-logic NRA)(assert (forall ((x Int)) false))(check-sat)";
    let decision = decide_with(script, None).unwrap();
    assert_eq!(decision.verdict, Verdict::Sat);
    assert!(
        decision
            .statistics
            .contains(&(prove_smt::SMT_PARSER_ERRORS, Statistic::Count(1)))
    );
}

#[test]
fn checks_linear_coefficients_after_integer_to_real_coercions() {
    for operator in ["*", "/"] {
        for (factor, dropped, expected) in [
            ("(- 2)", true, Verdict::Sat),
            ("(- 2.0)", false, Verdict::Unsat),
        ] {
            let text = format!(
                "(set-logic AUFLIRA)(declare-const x Real)(assert (distinct ({operator} x {factor}) ({operator} x {factor})))(check-sat)"
            );
            let decision = decide_with(&text, None).unwrap();
            assert_eq!(decision.verdict, expected, "{text}");
            assert_eq!(
                decision
                    .statistics
                    .contains(&(prove_smt::SMT_PARSER_ERRORS, Statistic::Count(1))),
                dropped
            );
        }
    }
}

#[test]
fn reports_the_verdict_before_model_queries() {
    let script = "(set-option :produce-models true)(set-logic QF_LIA)(declare-const x Int)\
                  (assert (= x 6))(check-sat)(get-value (x))(get-model)(exit)";
    assert_eq!(decide_with(script, None).unwrap().verdict, Verdict::Sat);
}

#[test]
fn preserves_a_contradiction_with_an_unused_out_of_logic_binding() {
    let text = "(set-logic UFNIA)(assert (let ((x 1.0)) false))(check-sat)";
    assert!(check_script(text).unwrap().dropped.is_empty());
    assert_eq!(decide_with(text, None).unwrap().verdict, Verdict::Unsat);
}

// What the encoder writes is decided: a goal named |Goal|, a pattern, a negative numeral as
// (- 1), tlapm's rlimit and the final (exit).
#[test]
fn decides_what_tlapm_writes() {
    let script = "(set-option :rlimit 30000000)\n(set-logic UFNIA)\n(declare-sort Idv 0)\n\
                  (declare-fun smt__p (Int) Bool)\n(declare-fun smt__i () Int)\n\
                  (assert (forall ((smt__z Int)) (! (smt__p smt__z) :pattern ((smt__p smt__z)))))\n\
                  (assert (! (not (and (smt__p smt__i) (> smt__i (- 1)))) :named |Goal|))\n\
                  (assert (= smt__i 0))\n(check-sat)\n(exit)\n";
    assert_eq!(
        decide_with(script, None).map(|decision| decision.verdict),
        Ok(Verdict::Unsat)
    );
}

// Each let names the conjunction of the term before with itself: goal::quick_process splits the
// last into 2^59 conjuncts without taking a step, as Z3 5.3.3 does (`-T:20`: timeout at 9.4 GB).
// The size cap stops the decision and says why. Lets are outside the subset `decide` takes, so the
// solver is run on its own.
#[test]
fn stops_at_the_size_cap() {
    let text = (1..60).fold(
        "(declare-const x Bool)(declare-const y Bool)(assert (let ((n0 (and x y)))".to_string(),
        |text, index| {
            format!(
                "{text} (let ((n{index} (and n{} n{})))",
                index - 1,
                index - 1
            )
        },
    ) + " n59"
        + &")".repeat(61)
        + "(check-sat)";
    let stop = on_deep_stack(|| {
        let limit = ResourceLimit::new(&Limits::new(f64::INFINITY, None, None));
        let check = check_smt(&text, limit.clone()).map(|check| check.verdict);
        (check, limit.stop_reason())
    });
    assert_eq!(stop, (Err(SmtError::Canceled), Some(StopReason::Heap)));
}

#[test]
fn reads_the_parallel_bindings_of_a_constructor() {
    let script = "(set-logic UFNIA)\
                  (assert (forall ((smt__x Bool))\
                    (let ((smt__x true) (smt__y smt__x))\
                      (let ((smt__z smt__y) (smt__y smt__x))\
                        (exists ((smt__x Bool)) (and smt__z smt__y))))))(check-sat)";
    assert_eq!(
        decide_with(script, None).map(|decision| decision.verdict),
        Ok(Verdict::Unsat)
    );
}

#[test]
fn drops_only_the_assertion_with_an_ill_sorted_projection() {
    let declarations = "(set-logic UFNIA)(declare-sort Idv 0)\
                        (declare-fun smt__cast (Int) Idv)(declare-fun smt__x () Idv)";
    // Z3 parses even the unused RHS before entering the scope of the let.
    for projection in ["(smt__cast smt__x smt__x)", "(smt__cast smt__x)"] {
        let rejected = format!("(assert (let ((smt__a true) (smt__b {projection})) false))");
        for (rest, verdict) in [("", Verdict::Sat), ("(assert false)", Verdict::Unsat)] {
            let script = format!("{declarations}{rejected}{rest}(check-sat)");
            let read = check_script(&script).expect("the constructor's bindings");
            assert_eq!(read.dropped.len(), 1);
            assert_eq!(&script[read.dropped[0].clone()], rejected);
            assert_eq!(
                decide_with(&script, None).map(|decision| decision.verdict),
                Ok(verdict)
            );
        }
    }
}

// A multi-pattern over 2,910 terms of each of its two functions, with a weight that delays every
// one of its 8.5 million instances: Z3 5.3.3 answers sat in 4.5 s at 1.2 GB, and the port, which
// holds as much, answers too, under the cap.
#[test]
fn leaves_a_large_search_to_its_answer() {
    let mut text = String::from("(declare-fun f (Int) Bool)(declare-fun g (Int) Bool)");
    for index in 0..2910 {
        text += &format!("(declare-const c{index} Int)(assert (f c{index}))(assert (g c{index}))");
    }
    text += "(assert (forall ((x Int) (y Int)) (! (or (f x) (g y)) :pattern ((f x) (g y)) \
             :weight 100)))(check-sat)";
    assert_eq!(decide(&text), Ok(Verdict::Sat));
}

// Terms that take no step to build or to simplify: a negated disjunction 10,000 wide, the distinct
// of 1,000 constants and a product of 4,096 sums. Past the deadline, or once the signal is set,
// each stops while it is read, at its first step, since the clock is read without a step too.
#[test]
fn stops_a_large_term_at_the_deadline_without_a_step() {
    let declare = |count: usize, sort: &str| {
        (0..count)
            .map(|index| format!("(declare-fun smt__c{index} () {sort})\n"))
            .collect::<String>()
    };
    let constants = |count: usize| {
        (0..count)
            .map(|index| format!(" smt__c{index}"))
            .collect::<String>()
    };
    let product = (0..12).fold("(+ smt__c0 1)".to_string(), |term, _| {
        format!("(* {term} {term})")
    });
    let scripts = [
        format!(
            "{}(assert (not (or{})))",
            declare(10_000, "Bool"),
            constants(10_000)
        ),
        format!(
            "(declare-sort Idv 0)\n{}(assert (distinct{}))",
            declare(1_000, "Idv"),
            constants(1_000)
        ),
        format!("{}(assert (< {product} 0))", declare(1, "Int")),
    ];
    for script in scripts {
        let text = format!("(set-logic UFNIA)\n{script}\n(check-sat)\n");
        for (is_signaled, stop) in [(false, "time"), (true, "signal")] {
            let decision = on_deep_stack(|| {
                let limits = if is_signaled {
                    Limits::new(f64::INFINITY, Some(STEP_LIMIT), Some(Arc::new(|| true)))
                } else {
                    Limits::new(-1.0, Some(STEP_LIMIT), None)
                };
                prove_smt::decide(&text, &limits)
            })
            .map(|decision| get_decision_text(&decision));
            assert_eq!(decision, Ok(format!("unknown steps=1 stop={stop}")));
        }
    }
}

// Z3 4.8.9 (z3-solver 4.8.9.0 from PyPI, run as tlapm runs it, `-smt2 -v:0 AUTO_CONFIG=false
// smt.MBQI=true`, under `-T:60`) on tlapm's scripts under other logics: each `logics/<name>.smt`
// with its stdout as `<name>.z3`. The port drops the commands Z3 prints an error at, one error in
// each dropped command and none elsewhere.
#[test]
fn reads_a_script_under_its_logic_as_z3_does() {
    let directory = get_directory().join("logics");
    let mut names: Vec<String> = fs::read_dir(&directory)
        .expect("the logic fixtures")
        .filter_map(|entry| {
            let path = entry.ok()?.path();
            (path.extension()? == "smt").then(|| path.file_stem()?.to_str().map(str::to_owned))?
        })
        .collect();
    names.sort();
    for required in ["auflia-square", "qf_lra-numerals", "ufnia-square"] {
        assert!(names.iter().any(|name| name == required), "{required}");
    }
    for name in &names {
        let text = fs::read_to_string(directory.join(format!("{name}.smt"))).expect("a script");
        let recorded =
            fs::read_to_string(directory.join(format!("{name}.z3"))).expect("Z3's answer");
        let line_of = |byte: usize| text[..byte].matches('\n').count() + 1;
        let error_lines: Vec<usize> = recorded
            .lines()
            .filter_map(|line| {
                line.strip_prefix("(error \"line ")?
                    .split(' ')
                    .next()?
                    .parse()
                    .ok()
            })
            .collect();
        let verdict = recorded.lines().last().expect("a verdict");
        let decision = if verdict == "timeout" {
            on_deep_stack(|| prove_smt::decide(&text, &Limits::new(5_000.0, None, None)))
        } else {
            decide_with(&text, None)
        }
        .expect("the native decision");
        let script = check_script(&text).unwrap_or_else(|reason| panic!("{name}: {reason}"));
        let dropped: Vec<(usize, usize)> = script
            .dropped
            .iter()
            .map(|span| (line_of(span.start), line_of(span.end - 1)))
            .collect();
        assert_eq!(dropped.len(), error_lines.len(), "{name}: {dropped:?}");
        for line in &error_lines {
            let holders = dropped
                .iter()
                .filter(|(first, last)| (*first..=*last).contains(line))
                .count();
            assert_eq!(holders, 1, "{name}: Z3's error at line {line}");
        }
        let statistic = |key| {
            decision
                .statistics
                .iter()
                .find(|(name, _)| *name == key)
                .map(|(_, value)| value)
        };
        let ignored = recorded.lines().find_map(|line| {
            line.strip_prefix("; ignoring unsupported logic ")?
                .split_whitespace()
                .next()
        });
        assert_eq!(
            statistic(prove_smt::SMT_IGNORED_LOGIC),
            ignored
                .map(|logic| Statistic::Text(logic.to_owned()))
                .as_ref(),
            "{name}"
        );
        assert_eq!(
            statistic(prove_smt::SMT_PARSER_ERRORS),
            (!error_lines.is_empty())
                .then_some(Statistic::Count(error_lines.len() as u64))
                .as_ref(),
            "{name}"
        );
        if verdict == "timeout" {
            assert_eq!(
                statistic("stop"),
                Some(&Statistic::Text("time".into())),
                "{name}"
            );
            assert_eq!(decision.verdict, Verdict::Unknown, "{name}");
        } else {
            assert_eq!(decision.verdict.name(), verdict, "{name}");
        }
    }
}

#[test]
fn quantified_tactics_prove_membership_under_the_selected_logic() {
    let cup = fs::read_to_string(get_directory().join("logics/uf-cup.smt")).unwrap();
    for logic in ["AUFLIA", "AUFLIRA", "AUFNIRA", "UFLRA"] {
        let script = cup.replace("(set-logic UF)", &format!("(set-logic {logic})"));
        let result = decide_with(&script, None).unwrap();
        assert_eq!(result.verdict, Verdict::Unsat, "{logic}");
        assert!(result.statistics.iter().any(|(key, value)| {
            *key == "instances" && matches!(value, Statistic::Count(n) if *n > 0)
        }));
        let limited = format!("(set-option :rlimit 10)\n{script}");
        assert!(check_script(&limited).is_err());
    }
}

#[test]
fn auflia_uses_the_regular_smt_kernel_for_large_goals() {
    // Z3 4.8.9's num-exprs exceeds 128 after mk_no_solve_eq_preprocessor on this obligation.
    let script = read("clean_proof-39.smt").replace("(set-logic UFNIA)", "(set-logic AUFLIA)");
    let result = decide_with(&script, None).unwrap();
    assert_eq!(result.verdict, Verdict::Unsat);
    assert!(
        result
            .statistics
            .contains(&("instances", Statistic::Count(49)))
    );
}

#[test]
fn uflra_checks_finite_models_after_rejecting_integer_axioms() {
    let script = |name| read(name).replace("(set-logic UFNIA)", "(set-logic UFLRA)");
    let sets = decide_with(&script("Sets-3.smt"), None).unwrap();
    assert_eq!(sets.verdict, Verdict::Sat);
    let finite_sets = script("FiniteSetTheorems_proofs-238.smt");
    let result =
        on_deep_stack(|| prove_smt::decide(&finite_sets, &Limits::new(500.0, None, None))).unwrap();
    if result.verdict != Verdict::Sat {
        assert_eq!(result.verdict, Verdict::Unknown);
        assert!(
            result
                .statistics
                .contains(&("stop", Statistic::Text("unsupported".into())))
        );
    }
}

#[test]
fn qflra_reads_numerals_as_reals_and_rejects_integer_division() {
    let script = "(set-logic QF_LRA)(assert (= (div 1 2) 0))\
                  (assert (distinct (- 2 1) 1))(check-sat)";
    let checked = check_script(script).unwrap();
    assert_eq!(checked.dropped.len(), 1);
    assert_eq!(
        &script[checked.dropped[0].clone()],
        "(assert (= (div 1 2) 0))"
    );
    assert_eq!(decide_with(script, None).unwrap().verdict, Verdict::Unsat);
}

// cmd_context installs no arithmetic names under UF, but numerals are still tokens. A refused
// set-logic installs the complete vocabulary. Checked with the Z3 4.8.9 release.
#[test]
fn default_logics_read_arithmetic_names_before_choosing_a_tactic() {
    let body = "(declare-fun smt__i () Int)(assert (= smt__i 1))(assert (= smt__i 0))
        (assert (= (+ 0 1) 2))(assert (exists ((smt__i Int)) false))";
    for (logic, dropped, verdict) in [
        ("UF", 5, Verdict::Sat),
        ("UFLIA", 0, Verdict::Unsat),
        ("BOGUS", 0, Verdict::Unsat),
    ] {
        let text = format!("(set-option :rlimit 0)(set-logic {logic}){body}(check-sat)");
        assert_eq!(check_script(&text).unwrap().dropped.len(), dropped);
        assert_eq!(decide_with(&text, None).unwrap().verdict, verdict);
    }
    for (logic, expected) in [("UF", Verdict::Unsat), ("QF_UF", Verdict::Sat)] {
        for equality in ["(= 0 1)", "(= 0.0 0.5)"] {
            let script = format!("(set-logic {logic})(assert {equality})(check-sat)");
            assert_eq!(
                decide_with(&script, None).unwrap().verdict,
                expected,
                "{script}"
            );
        }
    }
}

#[test]
fn checks_real_declarations_under_the_selected_logic() {
    let decl = "(declare-fun smt__TLA____Tt__Real () Real)";
    for (logic, dropped) in [("UFNIA", 1), ("QF_UF", 1), ("QF_LRA", 0), ("AUFLIRA", 0)] {
        let text = format!("(set-logic {logic}){decl}(assert false)(check-sat)");
        assert_eq!(check_script(&text).unwrap().dropped.len(), dropped);
        assert_eq!(decide_with(&text, None).unwrap().verdict, Verdict::Unsat);
    }

    let body = "(declare-fun smt__r () Real)(declare-fun smt__p (Real) Bool)
                (assert (smt__p smt__r))(assert (not (smt__p smt__r)))";
    for (logic, dropped, verdict) in [
        ("UFNIA", 4, Verdict::Sat),
        ("UF", 4, Verdict::Sat),
        ("QF_LRA", 3, Verdict::Sat),
        ("QF_UFLRA", 0, Verdict::Unsat),
        ("AUFLIRA", 0, Verdict::Unsat),
    ] {
        let text = format!("(set-logic {logic}){body}(check-sat)");
        assert_eq!(check_script(&text).unwrap().dropped.len(), dropped);
        assert_eq!(decide_with(&text, None).unwrap().verdict, verdict);
    }
    let text = "(set-logic QF_NRA)(declare-fun smt__r () Real)(assert (= smt__r 0))(check-sat)";
    assert_eq!(decide_with(text, None).unwrap().verdict, Verdict::Sat);
}

#[test]
fn checks_real_sort_obligations_under_the_specialist_tactics() {
    let negative_quantifier = "(set-logic HORN)(declare-sort Idv 0)(declare-fun smt__r () Real)
                               (assert (not (forall ((smt__v Idv)) (=> true true))))(check-sat)";
    let decision = decide_with(negative_quantifier, None).unwrap();
    assert_eq!(decision.verdict, Verdict::Unknown);
    assert!(decision.statistics.iter().all(|(key, _)| *key != "stop"));
    for (horn_bool, expected) in [
        ("(set-logic HORN)(declare-fun smt__r () Real)
         (declare-fun smt__p () Bool)(declare-fun smt__q () Bool)
         (assert smt__p)(assert (not smt__q))(assert (=> smt__p smt__q))
         (check-sat)", Verdict::Unsat),
        ("(set-logic HORN)(declare-sort Idv 0)(declare-fun smt__r () Real)(declare-fun smt__p (Idv) Bool)
         (assert (forall ((smt__x Idv)) (smt__p smt__x)))
         (assert (forall ((smt__x Idv)) (not (smt__p smt__x))))(check-sat)", Verdict::Unsat),
        ("(set-logic HORN)(declare-fun smt__p (Real) Bool)
         (assert (smt__p 1.5))(assert (not (smt__p 1.5)))(check-sat)", Verdict::Unsat),
        ("(set-logic HORN)(declare-sort Idv 0)(declare-fun smt__r () Real)
         (declare-fun smt__p (Idv) Bool)(declare-fun smt__q (Idv) Bool)
         (assert (forall ((smt__x Idv)) (smt__p smt__x)))
         (assert (forall ((smt__x Idv)) (smt__q smt__x)))
         (assert (forall ((smt__x Idv)) (not (or (smt__p smt__x) (smt__q smt__x)))))(check-sat)", Verdict::Unsat),
        ("(set-logic HORN)(declare-sort Idv 0)(declare-fun smt__r () Real)
         (declare-fun smt__p (Idv) Bool)(declare-fun smt__q (Idv) Bool)
         (assert (forall ((smt__x Idv)) (smt__p smt__x)))
         (assert (forall ((smt__x Idv)) (smt__q smt__x)))
         (assert (forall ((smt__x Idv)) (=> (smt__p smt__x) (not (smt__q smt__x)))))(check-sat)", Verdict::Unsat),
        ("(set-logic HORN)(declare-fun smt__r () Real)
         (declare-fun smt__p () Bool)(declare-fun smt__q () Bool)
         (assert smt__p)(assert (not smt__q))(assert (=> smt__p smt__q))
         (assert (or true smt__p smt__q))(check-sat)", Verdict::Unsat),
        ("(set-logic HORN)(declare-fun smt__r () Real)
         (declare-fun smt__p () Bool)(declare-fun smt__q () Bool)
         (assert (and false (or smt__p smt__q)))(check-sat)", Verdict::Unsat),
        ("(set-logic HORN)(declare-fun smt__r () Real)
         (declare-fun smt__p () Bool)(declare-fun smt__q () Bool)
         (assert smt__p)(assert (not smt__q))(assert (=> smt__p smt__q))
         (assert (or smt__p smt__p))(check-sat)", Verdict::Unknown),
        ("(set-logic HORN)(declare-fun smt__r () Real)
         (declare-fun smt__p () Bool)(declare-fun smt__q () Bool)
         (assert smt__p)(assert (not smt__q))(assert (=> smt__p smt__q))
         (assert (or (not smt__p) smt__p smt__q))(check-sat)", Verdict::Unknown),
        ("(set-logic HORN)(declare-sort Idv 0)(declare-fun smt__r () Real)
         (declare-fun smt__p (Idv) Bool)(declare-fun smt__q () Bool)
         (assert smt__q)(assert (=> smt__q (forall ((smt__x Idv)) (smt__p smt__x))))
         (assert (forall ((smt__x Idv)) (not (smt__p smt__x))))(check-sat)", Verdict::Unknown),
        ("(set-logic HORN)(declare-sort Idv 0)(declare-fun smt__r () Real)
         (declare-fun smt__p (Idv) Bool)(declare-fun smt__q () Bool)
         (assert (forall ((smt__x Idv)) (smt__p smt__x)))(assert (not smt__q))
         (assert (=> (exists ((smt__x Idv)) (smt__p smt__x)) smt__q))(check-sat)", Verdict::Unsat),
    ] {
        let decision = decide_with(horn_bool, None).unwrap();
        assert_eq!(decision.verdict, expected, "{horn_bool}");
        assert!(
            decision.statistics.iter().all(|(key, _)| *key != "stop"),
            "{horn_bool}"
        );
    }
    for (horn_arith, expected) in [
        ("(set-logic HORN)(declare-fun smt__p (Real) Bool)
         (assert (forall ((smt__x Real)) (=> (> smt__x 0) (smt__p smt__x))))
         (assert (not (smt__p 1.0)))(check-sat)", Verdict::Unsat),
        ("(set-logic HORN)(declare-fun smt__p (Real) Bool)
         (assert (smt__p 1.0))
         (assert (forall ((smt__x Real)) (=> (and (> smt__x 0) (smt__p smt__x)) (smt__p (+ smt__x 1)))))
         (assert (not (smt__p 2.0)))(check-sat)", Verdict::Unsat),
        ("(set-logic HORN)(declare-fun smt__p (Real) Bool)
         (assert (forall ((smt__x Real)) (=> (> (ite (> smt__x 0) smt__x (- smt__x)) 0) (smt__p smt__x))))
         (assert (not (smt__p 1.0)))(check-sat)", Verdict::Unsat),
        ("(set-logic HORN)(declare-fun smt__p (Real) Bool)(declare-fun smt__q (Real) Bool)
         (assert (forall ((smt__x Real)) (ite (> smt__x 0) (smt__p smt__x) (smt__q smt__x))))
         (assert (not (smt__p 1.0)))(check-sat)", Verdict::Unknown),
    ] {
        let check = check_smt(
            horn_arith,
            ResourceLimit::new(&Limits::new(f64::INFINITY, None, None)),
        )
        .unwrap();
        assert_eq!(check.verdict, expected, "{horn_arith}");
    }
    let wide_decls = (0..65)
        .map(|i| format!("(declare-fun smt__p{i} () Bool)"))
        .collect::<String>();
    let wide_disj = (0..65).map(|i| format!(" smt__p{i}")).collect::<String>();
    let wide_horn = format!(
        "(set-logic HORN)(declare-fun smt__r () Real){wide_decls}(declare-fun smt__q () Bool)
         (assert smt__p0)(assert (not smt__q))(assert (=> (or{wide_disj}) smt__q))(check-sat)"
    );
    let decision = decide_with(&wide_horn, None).unwrap();
    assert_eq!(decision.verdict, Verdict::Unsat);
    assert!(decision.statistics.iter().all(|(key, _)| *key != "stop"));
    for goal in [
        "(declare-fun smt__p () Bool)(declare-fun smt__q () Bool)
         (assert smt__p)(assert (not smt__q))(assert (= smt__p smt__q))",
        "(declare-fun smt__a () Idv)(declare-fun smt__p (Idv) Bool)
         (assert (forall ((smt__x Idv)) (smt__p smt__x)))(assert (not (smt__p smt__a)))",
    ] {
        let text = format!(
            "(set-logic HORN)(declare-sort Idv 0)(declare-fun smt__r () Real){goal}(check-sat)"
        );
        let decision = decide_with(&text, None).unwrap();
        assert_eq!(decision.verdict, Verdict::Unknown, "{text}");
        assert!(
            decision.statistics.iter().all(|(key, _)| *key != "stop"),
            "{text}"
        );
    }
    for sort in ["Real", "Int", "Bool", "Idv"] {
        let text = format!(
            "(set-logic HORN)(declare-sort Idv 0)(declare-fun smt__r () Real)
             (declare-fun smt__a () {sort})(declare-fun smt__p ({sort}) Bool)
             (assert (smt__p smt__a))(assert (not (smt__p smt__a)))(check-sat)"
        );
        let decision = decide_with(&text, None).unwrap();
        assert_eq!(decision.verdict, Verdict::Unknown, "{text}");
        assert!(
            decision.statistics.iter().all(|(key, _)| *key != "stop"),
            "{text}"
        );
    }
    for (logic, reflexive) in [("HORN", Verdict::Unknown), ("QF_FD", Verdict::Unsat)] {
        for (assertion, expected) in [
            ("(not false)", Verdict::Sat),
            ("(not (=> true true))", Verdict::Unsat),
            ("(not (= smt__x smt__x))", reflexive),
            (
                "(not (=> (= smt__x smt__y) (= smt__y smt__x)))",
                Verdict::Unknown,
            ),
        ] {
            let text = format!(
                "(set-logic {logic})(declare-sort Idv 0)(declare-fun smt__r () Real)
                 (declare-fun smt__x () Idv)(declare-fun smt__y () Idv)
                 (assert (! {assertion} :named |Goal|))(check-sat)"
            );
            let decision = decide_with(&text, None).unwrap();
            assert_eq!(decision.verdict, expected, "{text}");
            assert!(
                decision.statistics.iter().all(|(key, _)| *key != "stop"),
                "{text}"
            );
            let check = check_smt(
                &text,
                ResourceLimit::new(&Limits::new(f64::INFINITY, None, None)),
            );
            assert_eq!(check.unwrap().verdict, expected, "{text}");
        }
    }
}

#[test]
fn checks_coercions_in_real_function_applications() {
    let body = "(declare-fun smt__r () Real)(declare-fun smt__p (Real) Bool)
                (assert (smt__p (div smt__r smt__r)))(assert (not (smt__p (div smt__r smt__r))))";
    for (logic, dropped, verdict) in [
        ("QF_UFLRA", 2, Verdict::Sat),
        ("AUFLIRA", 2, Verdict::Sat),
        ("AUFNIRA", 0, Verdict::Unsat),
    ] {
        let text = format!("(set-logic {logic}){body}(check-sat)");
        assert_eq!(check_script(&text).unwrap().dropped.len(), dropped);
        assert_eq!(decide_with(&text, None).unwrap().verdict, verdict);
    }
}

#[test]
fn checks_expanded_arithmetic_and_specialist_logics_as_z3_4_8_9_does() {
    for (logic, body, expected, errors) in [
        (
            "QF_IDL",
            "(declare-const x Int)
             (declare-const y Int)
             (assert (<= (- x y) 0))
             (assert (< y x))",
            Verdict::Unsat,
            0,
        ),
        (
            "QF_IDL",
            "(declare-const x Int)
             (declare-const y Int)
             (assert (< (+ x y) (+ x y)))",
            Verdict::Sat,
            1,
        ),
        (
            "QF_RDL",
            "(declare-const x Real)
             (declare-const y Real)
             (assert (<= (- (+ x x) (+ y y)) 0))
             (assert (< y x))",
            Verdict::Unsat,
            0,
        ),
        (
            "QF_UFIDL",
            "(declare-fun f (Int) Int)
             (declare-const x Int)
             (assert (< (+ (f x) 3) (f x)))",
            Verdict::Unsat,
            0,
        ),
        (
            "QF_IDL",
            "(declare-const x Int)
             (declare-const y Int)
             (declare-const p Bool)
             (assert (< (ite p x y) x))
             (assert (<= x y))",
            Verdict::Unsat,
            0,
        ),
        (
            "QF_LRA",
            "(declare-const x Real)
             (define-fun scale ((a Real) (b Real)) Real (* a b))
             (assert (< (scale x 2) (+ x x)))",
            Verdict::Unsat,
            0,
        ),
        (
            "QF_LRA",
            "(declare-const x Real)
             (define-fun scale ((a Real) (b Real)) Real (* a b))
             (assert (< (scale x x) 0))",
            Verdict::Sat,
            1,
        ),
        (
            "QF_NRA",
            "(declare-const x Real)
             (define-fun scale ((a Real) (b Real)) Real (* a b))
             (assert (< (scale x x) 0))",
            Verdict::Unsat,
            0,
        ),
        (
            "UFLRA",
            "(declare-const x Real)
             (assert (let ((a (+ x 1)) (b 1)) (< (* b a) (+ x 1))))",
            Verdict::Unsat,
            0,
        ),
        (
            "AUFLIRA",
            "(declare-const x Real)
             (define-fun twice ((a Real)) Real (* a 2))
             (assert (let ((k 1)) (< (twice x) (* (+ k k) x))))",
            Verdict::Sat,
            1,
        ),
        (
            "AUFLIRA",
            "(declare-const x Real)
             (assert (let ((k 1)) (< (* k x) x)))",
            Verdict::Unsat,
            0,
        ),
        (
            "QF_LRA",
            "(declare-const x Real)
             (push 1)
             (assert (< (* x x) 0))
             (pop 1)
             (define-fun f ((n Real)) Real n)
             (assert (< (f x) x))",
            Verdict::Unsat,
            1,
        ),
        ("QF_LRA", "(assert (< (abs (- 1.5)) 0))", Verdict::Unsat, 0),
        (
            "QF_LRA",
            "(declare-const x Real)
             (assert (or (xor (and (< (+ (* x)) x)))))",
            Verdict::Unsat,
            0,
        ),
        (
            "QF_NRA",
            "(declare-const x Real)
             (assert (not (distinct (abs x))))",
            Verdict::Unsat,
            0,
        ),
        (
            "AUFLIRA",
            "(assert (distinct (div 19 3 2) 3))
             (assert (distinct (/ 24.0 2.0 3.0) 4.0))",
            Verdict::Unsat,
            0,
        ),
        (
            "AUFLIRA",
            "(assert (distinct (to_int 1) 1))
             (assert (distinct (to_real 1.5) 1.0))
             (assert (not (is_int 1)))",
            Verdict::Unsat,
            0,
        ),
        (
            "AUFLIRA",
            "(declare-const p Bool)
             (assert (distinct (ite p 1 1.0) 1.0))",
            Verdict::Unsat,
            0,
        ),
        ("QF_LRA", "(assert (= (to_real 1.0) 0.0))", Verdict::Sat, 1),
        (
            "HORN",
            "(declare-fun p (Int) Bool)
             (assert (forall ((x Int)) (=> (> x 0) (p x))))
             (assert (not (p 1)))",
            Verdict::Unsat,
            0,
        ),
        (
            "HORN",
            "(declare-const x Int)
             (assert (= x 1))",
            Verdict::Unknown,
            0,
        ),
        (
            "QF_FD",
            "(declare-sort U 0)
             (declare-const x U)
             (declare-const y U)
             (assert (distinct x y))",
            Verdict::Unknown,
            0,
        ),
        (
            "QF_FD",
            "(declare-const x Int)
             (assert (> x 0))",
            Verdict::Unknown,
            0,
        ),
        (
            "QF_FD",
            "(declare-const x Int)
             (assert (> x 0))
             (assert (< x 3))",
            Verdict::Sat,
            0,
        ),
        (
            "QF_FD",
            "(declare-const x Int)
             (assert (= x 1))",
            Verdict::Sat,
            0,
        ),
        (
            "AUFLIRA",
            "(assert (distinct (rem (- 7) 3) 2))",
            Verdict::Unsat,
            0,
        ),
        (
            "UFNIA",
            "(assert (distinct (rem 7 (- 3)) (- 1)))",
            Verdict::Unsat,
            0,
        ),
        (
            "QF_LIA",
            "(declare-const x Int)
             (assert (distinct (rem x (- 3)) (- (mod x (- 3)))))",
            Verdict::Unsat,
            0,
        ),
        (
            "QF_LIA",
            "(declare-const x Int)
             (assert (distinct (rem x 1) 0))",
            Verdict::Unsat,
            0,
        ),
        (
            "AUFLIRA",
            "(declare-const x Int)
             (declare-const y Int)
             (assert (distinct (rem x y) (rem x y)))",
            Verdict::Sat,
            1,
        ),
        (
            "QF_FD",
            "(declare-const x Int)
             (assert (distinct (is_int x) (is_int x)))",
            Verdict::Sat,
            1,
        ),
        (
            "QF_LIA",
            "(declare-const x Int)
             (assert (distinct (is_int x) (is_int x)))",
            Verdict::Sat,
            1,
        ),
        (
            "HORN",
            "(declare-const p Bool)
             (declare-const q Bool)
             (assert (ite q p (not p)))",
            Verdict::Unknown,
            0,
        ),
        (
            "HORN",
            "(declare-const p Bool)
             (declare-const q Bool)
             (assert (or p q))",
            Verdict::Unknown,
            0,
        ),
        (
            "QF_FD",
            "(declare-const x Int)
             (assert (and (> x 2) (< x 1)))",
            Verdict::Unknown,
            0,
        ),
        (
            "QF_FD",
            "(declare-const x Int)
             (assert (< 1 x))
             (assert (not (< 3 x)))",
            Verdict::Sat,
            0,
        ),
        (
            "QF_FD",
            "(declare-const x Int)
             (assert (>= x (- 3)))
             (assert (<= x (- 2)))",
            Verdict::Sat,
            0,
        ),
        (
            "QF_NRA",
            "(assert (let ((k (forall ((x Real)) (> x 0)))) false))",
            Verdict::Unsat,
            0,
        ),
        (
            "QF_NRA",
            "(assert (forall ((x Real)) (> x 0)))(assert (let ((x 1)) (< x 0)))",
            Verdict::Unsat,
            1,
        ),
        (
            "QF_NRA",
            "(define-fun q ((r Real)) Bool (forall ((x Real)) (< x r)))(assert (q 0))",
            Verdict::Sat,
            1,
        ),
    ] {
        let script = format!("(set-logic {logic}){body}(check-sat)");
        let decision = decide_with(&script, None).unwrap();
        assert_eq!(decision.verdict, expected, "{script}");
        assert!(
            decision.statistics.iter().all(|(key, _)| *key != "stop"),
            "{script}"
        );
        assert_eq!(
            check_script(&script).unwrap().dropped.len(),
            errors,
            "{script}"
        );
    }
}

#[test]
fn finite_domain_bounds_do_not_cross_incremental_flushes() {
    let script = "(set-logic QF_FD)(declare-const x Int)
                  (assert (> x 0))(push 1)(assert (< x 3))(check-sat)";
    assert_eq!(decide_with(script, None).unwrap().verdict, Verdict::Unknown);
}

#[test]
fn declines_uncalibrated_resource_limits_on_new_arithmetic_forms() {
    for (steps, term) in [
        (6, "(rem 5 2)"),
        (20, "(abs x)"),
        (8, "(+ x)"),
        (14, "(div x 2 3)"),
    ] {
        let script = format!(
            "(set-option :rlimit {steps})(set-logic UFNIA)
            (declare-const x Int)(assert (= x 3))(assert (= {term} 20))(check-sat)"
        );
        let decision = decide_with(&script, None).unwrap();
        assert_eq!(decision.verdict, Verdict::Unknown);
        assert!(
            decision
                .statistics
                .contains(&("stop", Statistic::Text("unsupported".into())))
        );
    }
}

#[test]
fn horn_accepts_unary_arithmetic_and_remainder() {
    for term in ["(rem 5 2)", "(+ 3)"] {
        let script = format!("(set-logic HORN)(assert (= {term} 2))(check-sat)");
        let decision = decide_with(&script, None).unwrap();
        assert_eq!(decision.verdict, Verdict::Unsat);
        assert!(decision.statistics.iter().all(|(key, _)| *key != "stop"));
    }
}

#[test]
fn specialist_and_rejected_commands_decline_uncalibrated_script_limits() {
    for (logic, body) in [
        (
            "QF_FD",
            "(declare-const x Int)(assert (>= x 1))(assert (<= x 2))",
        ),
        (
            "QF_LRA",
            "(declare-const x Real)(define-fun scale ((a Real) (b Real)) Real (* a b))(assert (< (scale x x) 0))",
        ),
        (
            "UFNIA",
            "(declare-const x Int)(assert (= x 3))(assert (= (ite false x 0.5) 20))",
        ),
        (
            "UFNIA",
            "(declare-const x Int)(assert (= x 3))(assert (is_int x))",
        ),
    ] {
        let script = format!("(set-option :rlimit 1)(set-logic {logic}){body}(check-sat)");
        let decision = decide_with(&script, None).unwrap();
        assert_eq!(decision.verdict, Verdict::Unknown, "{script}");
        assert!(
            decision
                .statistics
                .contains(&("stop", Statistic::Text("unsupported".into())))
        );
        let limits = Limits::new(f64::INFINITY, None, None);
        assert!(
            matches!(
                check_smt(&script, ResourceLimit::new(&limits)),
                Err(SmtError::Unsupported(_))
            ),
            "{script}"
        );
    }
}
