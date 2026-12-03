use prove_decide::Limits;
use prove_smt::core::ast::{AstManager, OP_NOT, QuantifierData, SORT_BOOL, SmtSymbol};
use prove_smt::core::context::{Context, SmtParams};
use prove_smt::core::e_matching::MamKind;
use prove_smt::core::pattern_inference::PatternInference;
use prove_smt::core::qi_queue::Checker;
use prove_smt::util::rlimit::ResourceLimit;

const DEPTH: usize = 50_001;

fn manager() -> AstManager {
    AstManager::new(ResourceLimit::new(&Limits::new(f64::INFINITY, None, None)))
}

fn context() -> Context {
    let mut ctx = Context::new(
        manager(),
        SmtParams {
            is_mbqi: true,
            relevancy_level: 2,
        },
    )
    .unwrap();
    ctx.setup_context().unwrap();
    ctx
}

#[test]
fn infers_the_outer_pattern_below_a_deep_boolean_body() {
    let mut m = manager();
    let u = m.mk_sort("U");
    let p = m.mk_func_decl(SmtSymbol::Name("p".into()), &[u], SORT_BOOL, false);
    let q = m.mk_func_decl(SmtSymbol::Name("q".into()), &[u], SORT_BOOL, false);
    let outer = m.mk_var(1, u);
    let inner = m.mk_var(0, u);
    let p_outer = m.mk_app(p, &[outer], SORT_BOOL).unwrap();
    let q_inner = m.mk_app(q, &[inner], SORT_BOOL).unwrap();
    let body = m.mk_and(&[p_outer, q_inner]).unwrap();
    let mut body = m
        .mk_quantifier(QuantifierData {
            is_forall: false,
            sorts: vec![u],
            names: vec![SmtSymbol::Name("inner".into())],
            body,
            no_patterns: Vec::new(),
            patterns: vec![],
            weight: 1,
            qid: String::new(),
        })
        .unwrap();
    for _ in 0..DEPTH {
        body = m.mk_not(body).unwrap();
    }
    let result = PatternInference::new().infer(&mut m, 1, body, 1).unwrap();
    let p0 = m.mk_app(p, &[inner], SORT_BOOL).unwrap();
    assert_eq!(result.patterns, [m.mk_pattern(&[p0]).unwrap()]);
}

#[test]
fn checks_both_polarities_of_a_deep_instance() {
    let mut ctx = context();
    let mut body = ctx.m.true_expr;
    for _ in 0..DEPTH {
        body = ctx.m.mk_app(OP_NOT, &[body], SORT_BOOL).unwrap();
    }
    let mut checker = Checker::default();
    assert!(checker.is_unsat(&mut ctx, body, &[]).unwrap());
    assert!(!checker.is_sat(&mut ctx, body, &[]).unwrap());
}

#[test]
fn compiles_a_trigger_with_a_deep_ground_argument() {
    let mut ctx = context();
    let m = &mut ctx.m;
    let u = m.mk_sort("U");
    let f = m.mk_func_decl(SmtSymbol::Name("f".into()), &[u], u, false);
    let p = m.mk_func_decl(SmtSymbol::Name("p".into()), &[u, u], SORT_BOOL, false);
    let mut term = m.mk_fresh_const(None, u).unwrap();
    for _ in 0..DEPTH {
        term = m.mk_app(f, &[term], u).unwrap();
    }
    let var = m.mk_var(0, u);
    let body = m.mk_app(p, &[var, term], SORT_BOOL).unwrap();
    let pattern = m.mk_pattern(&[body]).unwrap();
    let quantifier = m
        .mk_quantifier(QuantifierData {
            is_forall: true,
            sorts: vec![u],
            names: vec![SmtSymbol::Name("x".into())],
            body,
            no_patterns: Vec::new(),
            patterns: vec![pattern],
            weight: 1,
            qid: String::new(),
        })
        .unwrap();
    ctx.mam_add_pattern(MamKind::Eager, quantifier, &[body])
        .unwrap();
    assert!(ctx.qmanager.mam(MamKind::Eager).has_work());
}

#[test]
fn finds_a_deep_congruent_instance_under_its_binding() {
    let mut ctx = context();
    let u = ctx.m.mk_sort("U");
    let f = ctx
        .m
        .mk_func_decl(SmtSymbol::Name("f".into()), &[u], u, false);
    let a = ctx.m.mk_fresh_const(None, u).unwrap();
    let mut instance = a;
    let mut pattern = ctx.m.mk_var(0, u);
    for _ in 0..DEPTH {
        pattern = ctx.m.mk_app(f, &[pattern], u).unwrap();
        instance = ctx.m.mk_app(f, &[instance], u).unwrap();
    }
    ctx.internalize(instance, false).unwrap();
    ctx.mark_as_relevant(instance).unwrap();
    let eq = ctx.m.mk_eq(pattern, instance).unwrap();
    let binding = ctx.get_enode(a).unwrap();
    let mut checker = Checker::default();
    assert!(checker.is_sat(&mut ctx, eq, &[binding]).unwrap());
    assert!(!checker.is_sat(&mut ctx, eq, &[]).unwrap());
}

#[test]
fn checks_nested_quantifiers_when_a_trigger_mentions_an_outer_variable() {
    use prove_decide::Verdict;
    use prove_smt::core::solver::check_smt;

    for (assertion, expected) in [("(p a b)", Verdict::Sat), ("(not (p a b))", Verdict::Unsat)] {
        let text = format!(
            "(set-logic UF)(declare-sort U 0)
             (declare-fun p (U U) Bool)(declare-fun f (U U) U)
             (declare-fun a () U)(declare-fun b () U)
             (assert (forall ((x U)) (forall ((y U)) (! (p x y) :pattern ((f x y))))))
             (assert {assertion})(check-sat)"
        );
        let limits = ResourceLimit::new(&Limits::new(f64::INFINITY, None, None));
        assert_eq!(check_smt(&text, limits).unwrap().verdict, expected);
    }
}
