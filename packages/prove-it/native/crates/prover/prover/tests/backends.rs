use prove_it_prover::{Limits, Verdict, decide};
use prove_obligations::errors::ObligationError;
use prove_obligations::expression::{
    Builtin, Expr, ExprCore, Level, Sequent, Time, Visibility, apply_builtin, expr, get_fact,
    get_fresh,
};
use prove_obligations::index::{ObligationSource, get_obligations};
use prove_obligations::isabelle::encode::encode_isabelle;
use prove_obligations::ship::encode_for_backend;
use prove_obligations::smt::rewrite::EncodingSession;
use prove_obligations::zenon::encode::encode_zenon;

fn irregular_equality(index: isize) -> Expr {
    let args = vec![
        expr(ExprCore::Ix { index }),
        expr(ExprCore::Opaque { name: "p".into() }),
    ];
    let equality = apply_builtin(Builtin::Eq, args, &Default::default());
    apply_builtin(Builtin::Irregular, vec![equality], &Default::default())
}

#[test]
fn irregular_atoms_use_the_names_in_scope() {
    let context = vec![
        get_fresh("x_", Level::Constant, 0),
        get_fresh("x_", Level::Constant, 0),
        get_fact(
            irregular_equality(1),
            Visibility::Visible,
            Time::Always,
            None,
        ),
    ];
    let inner = "hash'c61357084e95a801f078f0cf1f614ff3";
    let outer = "hash'619a2200970ecaec40c7feb60d69b7a9";
    for (index, atom, expected) in [(2, inner, Verdict::Unsat), (3, outer, Verdict::Unknown)] {
        let sequent = Sequent {
            context: context.clone(),
            active: irregular_equality(index),
        };
        let isabelle = encode_isabelle(1, &sequent, "auto").unwrap();
        let (_, lemma) = isabelle.split_once("lemma ob'1:\n").unwrap();
        assert_eq!(
            lemma,
            format!(
                "fixes a_xunde_a\nfixes a_xunde_a_1\nassumes v'2: \"({inner})\"\n\
                 shows \"({atom})\"(is \"PROP ?ob'1\")\nproof -\nshow \"PROP ?ob'1\"\n\
                 using assms by auto\nqed\nend\n"
            ),
        );
        let zenon = encode_zenon(1, &sequent).unwrap();
        assert_eq!(
            zenon,
            format!(";; obligation #1\n$hyp \"v'2\" {inner}\n$goal {atom}")
        );
        for (backend, text) in [("isabelle", isabelle), ("zenon", zenon)] {
            let result = decide(backend, &text, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(result.verdict, expected, "{backend}: {text}");
        }
    }
}

#[test]
fn first_order_encoders_omit_decimal_assumptions_and_preserve_real_operators() {
    let module = ObligationSource {
        file: "Symbolic.tla".into(),
        source: r"---- MODULE Symbolic ----
EXTENDS Reals
THEOREM ASSUME 1.50 \in Real, Infinity \in Real PROVE Infinity / Infinity <= Infinity
OBVIOUS
THEOREM 1.50 \in Real
OBVIOUS
===="
            .into(),
    };
    let modules = get_obligations(&[module], &mut |_| None, None, &mut |_| {}).unwrap();
    let obligations = &modules[0].obligations;
    let encode = |index: usize, backend| {
        encode_for_backend(
            &obligations[index],
            backend,
            &mut EncodingSession::default(),
        )
    };
    let theory = encode(0, "isabelle").unwrap();
    assert_eq!(
        theory.split_once("lemma ob'1:\n").unwrap().1,
        r#"(* omitted temporal assumption : real constants *)
assumes v'1: "(((isInfinity) \<in> (isReal)))"
shows "((leq (((isa_slas_a ((isInfinity), (isInfinity)))), (isInfinity))))"(is "PROP ?ob'1")
proof -
show "PROP ?ob'1"
using assms by auto
qed
end
"#
    );
    assert_eq!(
        encode(0, "zenon").unwrap(),
        ";; obligation #1\n; omitted temporal assumption : Real number constants \n\
         $hyp \"v'1\" (TLA.in arith.Infinity\narith.R)\n\
         $goal (arith.le (arith.div arith.Infinity arith.Infinity)\narith.Infinity)"
    );
    for (backend, error) in [
        ("isabelle", "isabelle : unsupported operator real constants"),
        ("zenon", "Zenon: unsupported operator Real number constants"),
    ] {
        assert_eq!(encode(1, backend), Err(ObligationError::prover(error)));
    }
}

#[test]
fn zenon_checks_normalized_updates_and_actions() {
    let fixtures = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../tests/fixtures/zenon-encoder");
    let module = ObligationSource {
        file: "ZenonCases.tla".into(),
        source: std::fs::read_to_string(fixtures.join("ZenonCases.tla")).unwrap(),
    };
    let modules = get_obligations(&[module], &mut |_| None, None, &mut |_| {}).unwrap();
    let obligations = &modules[0].obligations;
    let encode = |id| {
        let obligation = obligations.iter().find(|ob| ob.id == id).unwrap();
        encode_for_backend(obligation, "zenon", &mut EncodingSession::default())
    };
    for (id, verdict) in [
        (1, Verdict::Unsat),
        (3, Verdict::Unsat),
        (5, Verdict::Unsat),
        (7, Verdict::Unsat),
        (9, Verdict::Unsat),
        (11, Verdict::Unsat),
        (23, Verdict::Unknown),
    ] {
        let text = encode(id).unwrap();
        let expected =
            std::fs::read_to_string(fixtures.join(format!("ZenonCases-{id}.znn"))).unwrap();
        assert_eq!(text, expected, "Zenon obligation #{id}");
        let result = decide("zenon", &text, &Limits::new(f64::INFINITY, None, None)).unwrap();
        assert_eq!(result.verdict, verdict, "Zenon obligation #{id}");
    }
    for (id, reason) in [
        (13, r"\AA or \EE"),
        (15, r"\AA or \EE"),
        (17, "Fair"),
        (19, "Fair"),
        (21, "complex EXCEPT"),
        (25, r"\AA or \EE"),
    ] {
        assert_eq!(
            encode(id),
            Err(ObligationError::prover(format!(
                "Zenon: unsupported operator {reason}"
            ))),
            "Zenon obligation #{id}",
        );
    }
}
