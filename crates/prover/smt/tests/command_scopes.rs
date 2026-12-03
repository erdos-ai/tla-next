use prove_decide::{Limits, Verdict};
use prove_smt::decide;

fn verdict(script: &str) -> Verdict {
    decide(script, &Limits::new(f64::INFINITY, None, None))
        .expect("a decision")
        .verdict
}

#[test]
fn restores_declarations_and_assertions_when_popping_scopes() {
    assert_eq!(
        verdict(
            "(set-logic ALL)(declare-const x Int)(assert (= x 1))
             (push 2)(declare-const p Bool)(assert p)(assert false)
             (pop 1)(declare-const p Int)(assert (= p x))
             (pop 1)(declare-const p Bool)(assert p)(check-sat)"
        ),
        Verdict::Sat,
    );
    assert_eq!(
        verdict(
            "(set-logic QF_LIA)(declare-const x Int)(assert (= x 1))
             (push 1)(assert false)(pop 1)(assert (= x 2))(check-sat)"
        ),
        Verdict::Unsat,
    );
}

#[test]
fn clears_assertions_at_every_level_and_preserves_scoped_definitions() {
    assert_eq!(
        verdict(
            "(set-logic QF_LIA)(declare-const x Int)(assert false)
             (push 1)(define-fun plus1 ((n Int)) Int (+ n 1))(assert false)
             (reset-assertions)(assert (> (plus1 x) x))(pop 1)
             (define-fun same ((n Int)) Int n)(assert (= (same x) x))(check-sat)"
        ),
        Verdict::Sat,
    );
    assert_eq!(
        verdict(
            "(set-logic QF_LIA)(push 1)(define-fun plus1 ((n Int)) Int (+ n 1))
             (reset-assertions)(assert (= (plus1 1) 1))(check-sat)"
        ),
        Verdict::Unsat,
    );
}

#[test]
fn checks_positive_and_negative_assumptions_in_the_active_scope() {
    assert_eq!(
        verdict("(declare-const p Bool)(check-sat-assuming (p (not p)))"),
        Verdict::Unsat,
    );
    assert_eq!(
        verdict(
            "(declare-const p Bool)(push 1)(assert (not p))(pop 1)
             (define-fun enabled () Bool true)(check-sat-assuming (p enabled))"
        ),
        Verdict::Sat,
    );
    assert_eq!(
        verdict("(assert false)(check-sat-assuming ())"),
        Verdict::Unsat,
    );
}

#[test]
fn rejects_scope_underflow_escaped_names_and_multiple_queries() {
    for script in [
        "(push 2)(pop 3)(check-sat)",
        "(push 1)(declare-const p Bool)(pop 1)(check-sat-assuming (p))",
        "(push 1)(declare-sort U 0)(pop 1)(declare-const x U)(check-sat)",
        "(check-sat)(assert false)(check-sat)",
        "(push 1)(define-fun k () Bool true)(pop 1)(assert k)(check-sat)",
        "(push 1)(define-fun k () Bool false)(pop 1)(define-fun k () Bool false)(assert k)(check-sat)",
        "(set-logic ALL)(define-fun f ((n Int)) Int n)(assert (= (f 0.5) 0))(check-sat)",
    ] {
        assert_eq!(verdict(script), Verdict::Unknown, "{script}");
    }
}

#[test]
fn named_assertions_keep_their_boolean_definition_after_reset() {
    for script in [
        "(declare-const p Bool)(assert (! p :named goal))(assert (not goal))(check-sat)",
        "(declare-const p Bool)(assert (! (not p) :named |goal|))(reset-assertions)
         (assert p)(check-sat-assuming (|goal|))",
        "(declare-const p Bool)(assert (! p :named a))(assert (! (not a) :named b))
         (reset-assertions)(check-sat-assuming (a b))",
    ] {
        assert_eq!(verdict(script), Verdict::Unsat, "{script}");
    }
    assert_eq!(
        verdict(
            "(push 1)(assert (! false :named inner))(pop 1)
             (declare-const p Bool)(assert (! p :named outer))(check-sat-assuming (outer))"
        ),
        Verdict::Sat,
    );
}

#[test]
fn declines_ambiguous_dropped_or_expired_assertion_names() {
    for script in [
        "(declare-const p Bool)(assert (! true :named p))(check-sat)",
        "(assert (! true :named a))(assert (! false :named a))(check-sat)",
        "(assert (! true :named a))(declare-const a Int)(check-sat)",
        "(assert (! true :named a))(define-fun a () Bool false)(check-sat)",
        "(push 1)(assert (! false :named a))(pop 1)(assert a)(check-sat)",
        "(set-logic QF_LIA)(declare-const x Int)(assert (! (= (* x x) 1) :named a))
         (assert (not a))(check-sat)",
    ] {
        assert_eq!(verdict(script), Verdict::Unknown, "{script}");
    }
}
