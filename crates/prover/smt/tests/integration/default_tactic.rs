use prove_decide::Limits;
use prove_smt::core::asserted_formulas::AssertedFormulas;
use prove_smt::core::ast::AstManager;
use prove_smt::core::quant_tactics::apply_default_tactic;
use prove_smt::core::smtlib_parser::parse_smtlib;
use prove_smt::util::rlimit::ResourceLimit;

#[test]
fn reduces_the_goal_as_z3s_default_preamble_does() {
    let cases = [
        (
            "(set-logic UF) (declare-sort Idv 0)
             (declare-fun x () Idv) (declare-fun y () Idv) (declare-fun z () Idv)
             (declare-fun P (Idv) Bool) (declare-fun f (Idv) Idv)
             (assert (= x (f y))) (assert (= y (f z))) (assert (P x))
             (assert (forall ((u Idv)) (P u)))",
            &["(P (f (f z)))", "(forall (1) (P (:var 0)))"][..],
        ),
        (
            "(set-logic UF) (declare-sort Idv 0)
             (declare-fun x () Idv) (declare-fun f (Idv) Idv) (declare-fun P (Idv) Bool)
             (assert (= x (f x))) (assert (forall ((u Idv)) (P u)))",
            &["(= x (f x))", "(forall (1) (P (:var 0)))"],
        ),
        (
            "(set-logic UFLIA) (declare-sort Idv 0) (declare-fun P (Idv) Bool)
             (declare-fun a () Int) (declare-fun b () Int)
             (assert (<= (+ a b) 10)) (assert (forall ((u Idv)) (P u)))",
            &["k!1", "(forall (1) (P (:var 0)))"],
        ),
        (
            "(set-logic UFLIA) (declare-fun c () Bool) (declare-fun Q (Int) Bool)
             (assert (forall ((u Int)) (Q (+ 1 (ite c (+ u 1) (+ u 2))))))",
            &["(forall (1) (Q (+ 1 (ite c 1 2) (:var 0))))"],
        ),
        (
            "(set-logic UFLIA) (declare-fun smt__c () Bool) (declare-fun smt__p (Int) Bool)
             (declare-fun smt__y () Int) (declare-fun smt__z () Int)
             (assert (smt__p (+ 3 (ite smt__c (+ smt__y smt__z 1) (+ smt__y smt__z 2)))))
             (assert (forall ((x Int)) (smt__p x))) (assert (smt__p smt__y)) (assert (smt__p smt__z))",
            &["(smt__p (+ 3 (ite smt__c 1 2) smt__z smt__y))", "(forall (1) (smt__p (:var 0)))",
              "(smt__p smt__y)", "(smt__p smt__z)"],
        ),
        (
            "(set-logic UFLIA) (declare-fun smt__y () Int)
             (declare-fun smt__p (Int) Bool) (declare-fun smt__q (Int) Bool)
             (declare-fun smt__r (Int) Bool) (declare-fun smt__s (Int) Bool)
             (assert (or (and (smt__p smt__y) (smt__q smt__y) (smt__r smt__y))
                         (and (smt__p smt__y) (smt__q smt__y) (smt__s smt__y))))
             (assert (forall ((x Int)) (smt__r x)))",
            &["(smt__q smt__y)", "(forall (1) (smt__r (:var 0)))", "(smt__p smt__y)",
              "(or (smt__r smt__y) (smt__s smt__y))"],
        ),
    ];
    for (script, expected) in cases {
        let limits = Limits::new(f64::INFINITY, None, None);
        let mut manager = AstManager::new(ResourceLimit::new(&limits));
        let parsed = parse_smtlib(script, &mut manager, |_, _| Ok(())).unwrap();
        let goal = apply_default_tactic(&mut manager, &parsed.assertions).unwrap();
        let forms: Vec<_> = goal
            .forms
            .items
            .iter()
            .map(|&expr| manager.to_string(expr))
            .collect();
        assert_eq!(forms, expected, "{script}");
    }
}

#[test]
fn charges_the_default_preamble_as_z3_does() {
    for (text, steps) in [
        (
            include_str!("../../../../../tests/fixtures/smt/logics/uf-cup.smt"),
            409 - 51,
        ),
        (
            include_str!("../../../../../tests/fixtures/smt/logics/uflia-square.smt"),
            629 - 99,
        ),
    ] {
        let limits = Limits::new(f64::INFINITY, None, None);
        let mut manager = AstManager::new(ResourceLimit::new(&limits));
        let mut incremental = AssertedFormulas::new(&manager);
        manager.limit.inc();
        let parsed = parse_smtlib(text, &mut manager, |m, assertion| {
            m.limit.inc();
            incremental.assert_expr(m, assertion)
        })
        .unwrap();
        let before = manager.limit.count();
        apply_default_tactic(&mut manager, &parsed.assertions).unwrap();
        assert_eq!(manager.limit.count() - before, steps);
    }
}

#[test]
fn declines_z3s_unsound_nested_modulo_substitution() {
    let script = "(set-logic UFLIA)
        (declare-sort Idv 0)
        (declare-fun smt__P (Idv) Bool)
        (declare-fun smt__u () Idv)
        (declare-fun smt__x () Int)
        (assert (smt__P smt__u))
        (assert (= (mod (mod smt__x 3) 2) 0))
        (assert (>= smt__x 1))
        (assert (<= smt__x 1))
        (check-sat)";
    let limits = Limits::new(f64::INFINITY, None, None);
    // Z3 4.8.9 reports sat with x = 1, which violates the nested modulo equality.
    assert_eq!(
        prove_smt::decide(script, &limits),
        Err(prove_decide::DecideError::Declined(
            "solve-eqs substitution through nested modulo equalities".into()
        ))
    );
}

#[test]
fn solves_specialist_arithmetic_goals_with_the_kernel() {
    use prove_decide::Verdict;
    use prove_smt::core::solver::check_smt;

    for (logic, sort, constraints, expected) in [
        (
            "QF_UFLRA",
            "Real",
            "(assert (> x 0.0))(assert (< x 1.0))",
            Verdict::Sat,
        ),
        (
            "UFLIA",
            "Int",
            "(assert (> x 0))(assert (< x 1))",
            Verdict::Unsat,
        ),
        (
            "UFLIA",
            "Int",
            "(assert (> x 0))(assert (<= x 1))",
            Verdict::Sat,
        ),
    ] {
        let input = format!("(set-logic {logic})(declare-fun x () {sort}){constraints}(check-sat)");
        let limit = ResourceLimit::new(&Limits::new(f64::INFINITY, None, None));
        assert_eq!(
            check_smt(&input, limit).unwrap().verdict,
            expected,
            "{input}"
        );
    }
}
