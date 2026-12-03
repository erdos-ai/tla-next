use prove_obligations::errors::ObligationError;
use prove_obligations::index::{ObligationSource, get_obligations};
use prove_obligations::ship::encode_for_backend;
use prove_obligations::smt::rewrite::EncodingSession;
use prove_obligations::tlaps_module::TLAPS_MODULE;

fn encode(source: &str) -> Vec<Result<String, ObligationError>> {
    let modules = get_obligations(
        &[ObligationSource {
            file: "M.tla".into(),
            source: source.into(),
        }],
        &mut |name| {
            (name == "TLAPS").then(|| ObligationSource {
                file: "TLAPS.tla".into(),
                source: TLAPS_MODULE.to_owned(),
            })
        },
        None,
        &mut |_| {},
    )
    .unwrap();
    let mut session = EncodingSession::default();
    modules
        .into_iter()
        .flat_map(|m| m.obligations)
        .map(|ob| encode_for_backend(&ob, "smt", &mut session))
        .collect()
}

#[test]
fn resolves_primed_names_in_temporal_and_omitted_binders() {
    let results = encode(
        r#"---- MODULE M ----
EXTENDS TLAPS
Shadow == \EE x,x_prime : x'
THEOREM Shadow BY SMT DEF Shadow
THEOREM ASSUME ASSUME NEW F(_) PROVE Shadow
        PROVE TRUE \/ FALSE
BY SMT DEF Shadow
THEOREM ASSUME NEW STATE y PROVE y' BY SMT
===="#,
    );
    assert_eq!(
        results[0],
        Err(ObligationError::prover(
            "Backend.Smtlib: Unsupported expression"
        ))
    );
    assert_eq!(
        results[2].as_deref(),
        Ok(concat!(
            "(set-logic UFNIA)\n(declare-sort Idv 0)\n",
            "(declare-fun smt__TLA____Tt__Idv () Idv)\n",
            "(assert (! (not (or true false)) :named |Goal|))\n(check-sat)\n(exit)"
        ))
    );
    assert_eq!(
        results[4],
        Err(ObligationError::prover("Unexpected error in SMT back-end"))
    );
}

#[test]
fn tlc_and_sequence_builtins_report_smt_type_synthesis_failures() {
    let mut source =
        String::from("---- MODULE M ----\nEXTENDS TLC, Sequences, TLAPS\nCONSTANT x\n");
    let cases = [
        ("Print(x,x)", "Print"),
        ("PrintT(x)", "PrintT"),
        ("Assert(x,x)", "Assert"),
        ("TLCGet(x)", "TLCGet"),
        ("TLCSet(x,x)", "TLCSet"),
        ("Permutations(x)", "Permutations"),
        ("RandomElement(x)", "RandomElement"),
        ("ToString(x)", "ToString"),
        ("SortSeq(x,x)", "SortSeq"),
        ("(x :> x)", ":>"),
        ("(x @@ x)", "@@"),
        ("BSeq(x,x)", "BSeq"),
        ("Any", "Any"),
        ("JavaTime", "JavaTime"),
    ];
    for (expression, name) in cases {
        source.push_str(&format!("THEOREM {expression} BY SMT DEF {name}\n"));
    }
    source.push_str("====");
    let results = encode(&source);
    assert_eq!(results.len(), cases.len() * 2);
    for ((_, name), pair) in cases.iter().zip(results.as_chunks::<2>().0) {
        let reason = if matches!(*name, "Any" | "JavaTime") {
            "Type.Synthesize: Unexpected builtin"
        } else {
            "Type.Synthesize: Unexpected left operand"
        };
        assert_eq!(pair[0], Err(ObligationError::prover(reason)), "{name}");
    }
}

#[test]
fn standardizes_large_integer_literals_after_type_synthesis() {
    let results = encode(
        r#"---- MODULE M ----
EXTENDS Reals, TLAPS
CONSTANT x
THEOREM 4611686018427387904 = x BY SMT
THEOREM -4611686018427387904 = x BY SMT DEF -
THEOREM 4611686018427387903 = x BY SMT
THEOREM (CASE x -> 4611686018427387904) = Real BY SMT DEF Real
THEOREM Real = (CASE x -> 4611686018427387904) BY SMT DEF Real
THEOREM (4611686018427387904 = x) /\ (x / x = x) BY SMT DEF /
===="#,
    );
    for index in [0, 2, 6] {
        assert_eq!(
            results[index],
            Err(ObligationError::prover("int_of_string"))
        );
    }
    assert!(
        results[4]
            .as_ref()
            .unwrap()
            .contains("(smt__TLA____Cast__Int 4611686018427387903)")
    );
    assert_eq!(
        results[8],
        Err(ObligationError::prover(
            "Encode.Standardize: Unexpected builtin 'Real'"
        ))
    );
    assert_eq!(
        results[10],
        Err(ObligationError::prover(
            "Type.Synthesize: Unexpected left operand"
        ))
    );
}

#[test]
fn flattens_only_visible_multi_bound_set_images() {
    let results = encode(
        r#"---- MODULE M ----
EXTENDS TLAPS, Integers
CONSTANTS S, T, U
THEOREM { x + y : x,y \in S } = S BY SMT
THEOREM { x + y : x \in S, y \in T } = S BY SMT
THEOREM { y : x \in S, y \in T } = S BY SMT
THEOREM { <<x,y,z>> : x \in S, y \in T,z \in U } = S BY SMT
THEOREM ASSUME ASSUME NEW F(_) PROVE {x : x,y \in S} = S PROVE FALSE \/ TRUE BY SMT
===="#,
    );
    for index in [0, 2, 4, 6] {
        assert_eq!(
            results[index],
            Err(ObligationError::prover("Unexpected error in SMT back-end"))
        );
    }
    let omitted = results[8].as_ref().unwrap();
    assert!(omitted.contains(":named |Goal|"));
    assert!(!omitted.contains("flatnd"));
}

#[test]
fn prepared_local_let_bindings_use_the_outer_scope_for_their_values() {
    use prove_obligations::expression::{Builtin, Defn, DefnCore, Expr, ExprCore, Sequent, expr};
    use prove_obligations::smt::encode::encode_smt;
    let truth = expr(ExprCore::Internal {
        builtin: Builtin::TRUE,
    });
    let falsity = expr(ExprCore::Internal {
        builtin: Builtin::FALSE,
    });
    let ix = expr(ExprCore::Ix { index: 1 });
    let binding = |name: &str, body| Defn {
        core: DefnCore::Operator {
            name: name.to_owned(),
            body,
        },
        location: None,
    };
    let local = |definitions, body| expr(ExprCore::Let { definitions, body });
    let empty_apply = expr(ExprCore::Apply {
        operator: expr(ExprCore::If {
            condition: truth.clone(),
            consequent: truth.clone(),
            alternative: truth.clone(),
        }),
        args: vec![],
    });
    let check = |active: Expr, goal: &str| {
        let sequent = Sequent {
            context: Vec::new(),
            active,
        };
        assert_eq!(
            encode_smt(&sequent, "UFNIA", &mut EncodingSession::default()).unwrap(),
            format!(
                "(set-logic UFNIA)\n(assert (! (not {goal}) :named |Goal|))\n(check-sat)\n(exit)"
            )
        );
    };
    check(empty_apply, "(ite true true true)");
    check(
        local(vec![binding("a", truth.clone())], ix.clone()),
        "(let ((smt__a true)) smt__a)",
    );
    check(
        local(
            vec![binding("a", truth.clone()), binding("b", falsity)],
            ix.clone(),
        ),
        "(let ((smt__b false) (smt__a true)) smt__b)",
    );
    check(
        local(
            vec![binding("a", truth)],
            local(vec![binding("b", ix.clone())], ix),
        ),
        "(let ((smt__a true)) (let ((smt__b smt__a)) smt__b))",
    );
}

#[test]
fn prepared_simultaneous_let_indexes_its_rhs_in_the_printed_context() {
    use prove_obligations::expression::{
        Bound, BoundDomain, Builtin, Defn, DefnCore, ExprCore, HypCore, Level, Quantifier, Sequent,
        Time, Visibility, expr, get_fresh, hyp,
    };
    use prove_obligations::smt::encode::encode_smt;
    let ix = |index| expr(ExprCore::Ix { index });
    let truth = expr(ExprCore::Internal {
        builtin: Builtin::TRUE,
    });
    let local = |rhs| {
        expr(ExprCore::Let {
            definitions: [("a", truth.clone()), ("b", rhs)]
                .into_iter()
                .map(|(name, body)| Defn {
                    core: DefnCore::Operator {
                        name: name.to_owned(),
                        body,
                    },
                    location: None,
                })
                .collect(),
            body: ix(1),
        })
    };
    let encode = |context, active| {
        encode_smt(
            &Sequent { context, active },
            "UFNIA",
            &mut EncodingSession::default(),
        )
    };
    let outer = get_fresh("outer", Level::Constant, 0);
    let hidden = hyp(HypCore::Fact {
        expression: truth.clone(),
        visibility: Visibility::Hidden,
        time: Time::Now,
        use_location: None,
    });
    let quant = |body| {
        expr(ExprCore::Quant {
            quantifier: Quantifier::Exists,
            bounds: vec![Bound {
                name: "x".into(),
                level: Level::Constant,
                domain: BoundDomain::NoDomain,
            }],
            body,
        })
    };
    let eq = |a, b| {
        expr(ExprCore::Apply {
            operator: expr(ExprCore::Internal {
                builtin: Builtin::Eq,
            }),
            args: vec![a, b],
        })
    };
    for (context, active, rhs) in [
        (vec![outer.clone()], local(ix(1)), "smt__outer"),
        (vec![outer.clone()], local(ix(2)), "smt__TLA____Tt__Idv"),
        (
            vec![outer.clone()],
            local(eq(ix(1), truth.clone())),
            "(= (smt__TLA____BoolSet smt__outer) (smt__TLA____BoolSet true))",
        ),
        (
            vec![outer.clone()],
            local(quant(eq(ix(2), ix(1)))),
            "(exists ((smt__x Idv)) (= (smt__TLA____BoolSet smt__outer) smt__x))",
        ),
        (
            vec![outer.clone()],
            local(expr(ExprCore::SetEnum {
                elements: vec![ix(1)],
            })),
            "(smt__TLA____Mem (smt__TLA____BoolSet smt__outer))",
        ),
        (vec![outer, hidden], local(ix(1)), "smt__"),
        (vec![], quant(local(ix(1))), "smt__x"),
    ] {
        let text = encode(context, active).unwrap();
        assert!(
            text.contains(&format!("(let ((smt__b {rhs}) (smt__a true)) smt__b)")),
            "{text}"
        );
    }
    assert_eq!(
        encode(vec![], local(ix(1))),
        Err(ObligationError::prover("nth"))
    );
}
