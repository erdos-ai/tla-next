//! The encoding tests of `obligation-zenon.test.ts`, `obligation-isabelle.test.ts`, `ptl.test.ts`
//! and `prove.test.ts`, on the same fixtures: each text `encode_for_backend` gives must equal the
//! one tlapm wrote, less comments and line breaks.

use std::path::{Path, PathBuf};

use prove_obligations::errors::ObligationError;
use prove_obligations::index::{ObligationSource, PrintedObligation, get_obligations};
use prove_obligations::ship::encode_for_backend;
use prove_obligations::smt::rewrite::EncodingSession;
use prove_obligations::tlaps_module::TLAPS_MODULE;

fn get_fixtures(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../tests/fixtures")
        .join(name)
}

fn read(path: &Path) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

fn get_module_obligations(
    name: &str,
    source: String,
    load_module: &mut dyn FnMut(&str) -> Option<ObligationSource>,
) -> Vec<PrintedObligation> {
    get_obligations(
        &[ObligationSource {
            file: format!("{name}.tla"),
            source,
        }],
        load_module,
        None,
        &mut |_| {},
    )
    .expect("the module has obligations")
    .into_iter()
    .flat_map(|result| result.obligations)
    .collect()
}

fn find_obligation(obligations: &[PrintedObligation], id: usize) -> &PrintedObligation {
    obligations
        .iter()
        .find(|obligation| obligation.id == id)
        .unwrap_or_else(|| panic!("no obligation {id}"))
}

fn encode(obligation: &PrintedObligation, prover: &str) -> Result<String, ObligationError> {
    encode_for_backend(obligation, prover, &mut EncodingSession::default())
}

fn collapse_whitespace(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

// Leaves out the lines that start with `;`: tlapm's comments.
fn remove_line_comments(text: &str) -> String {
    text.lines()
        .filter(|line| !line.starts_with(';'))
        .collect::<Vec<_>>()
        .join("\n")
}

// tlapm's theories differ from TLA Next's only in comments, line breaks, and the theory's name,
// which tlapm takes from a temporary file.
fn normalize_theory(text: &str) -> String {
    let mut uncommented = String::new();
    let mut rest = text;
    while let Some(start) = rest.find("(*") {
        uncommented.push_str(&rest[..start]);
        match rest[start + 2..].find("*)") {
            Some(end) => rest = &rest[start + 2 + end + 2..],
            None => {
                rest = &rest[start..];
                break;
            }
        }
    }
    uncommented.push_str(rest);
    let is_word = |character: char| character.is_ascii_alphanumeric() || character == '_';
    let mut renamed = String::new();
    let mut rest = uncommented.as_str();
    while let Some(start) = rest.find("tlapm_") {
        let is_word_start = !renamed.chars().last().is_some_and(is_word)
            && !rest[..start].chars().last().is_some_and(is_word);
        let after = &rest[start + "tlapm_".len()..];
        let digits = after
            .find(|character: char| !matches!(character, '0'..='9' | 'a'..='f'))
            .unwrap_or(after.len());
        let is_word_end = !after[digits..].chars().next().is_some_and(is_word);
        renamed.push_str(&rest[..start]);
        if is_word_start && digits > 0 && is_word_end {
            renamed.push_str("tlapm");
            rest = &after[digits..];
        } else {
            renamed.push_str("tlapm_");
            rest = after;
        }
    }
    renamed.push_str(rest);
    collapse_whitespace(&renamed)
}

#[test]
fn based_numerals_ship_as_their_decimal_values() {
    let obligations = |numerals| {
        get_module_obligations(
            "Numerals",
            format!(
                "---- MODULE Numerals ----\nTHEOREM T == {numerals} = <<5, 8, 10>>\nOBVIOUS\n===="
            ),
            &mut |_| None,
        )
    };
    let based = obligations(r"<<\b101, \o10, \h0A>>");
    let decimal = obligations("<<5, 8, 10>>");
    for prover in ["isabelle", "zenon", "z3"] {
        assert_eq!(
            encode(&based[0], prover).unwrap(),
            encode(&decimal[0], prover).unwrap(),
            "{prover}"
        );
    }
    let limits = obligations(r"<<\h3fffffffffffffff, \h4000000000000000, \h7fffffffffffffff>>");
    assert!(
        collapse_whitespace(&limits[0].text().unwrap())
            .contains("<<4611686018427387903, -4611686018427387904, -1>>")
    );
    let overflow = get_obligations(
        &[ObligationSource {
            file: "Overflow.tla".into(),
            source: r"---- MODULE Overflow ----
THEOREM T == \h8000000000000000 = 0
OBVIOUS
===="
                .into(),
        }],
        &mut |_| None,
        None,
        &mut |_| {},
    );
    assert!(matches!(overflow, Err(error) if error == ObligationError::proof("int_of_string")));
}

#[test]
fn zenon_obligations_match_tlapm() {
    let fixtures = get_fixtures("zenon-encoder");
    let obligations =
        get_module_obligations("Encoder", read(&fixtures.join("Encoder.tla")), &mut |_| {
            None
        });
    let mut count = 0;
    for obligation in &obligations {
        let path = fixtures.join(format!("Encoder-{}.znn", obligation.id));
        if !path.exists() {
            continue;
        }
        count += 1;
        let text = encode(obligation, "zenon").expect("the obligation encodes");
        assert_eq!(
            collapse_whitespace(&remove_line_comments(&text)),
            collapse_whitespace(&remove_line_comments(&read(&path))),
            "obligation {}",
            obligation.id
        );
    }
    assert_eq!(count, 11);
}

#[test]
fn zenon_rejects_a_function_with_several_bounds() {
    // tlapm leaves Zenon an empty file for it.
    let fixtures = get_fixtures("zenon-encoder");
    let obligations =
        get_module_obligations("Encoder", read(&fixtures.join("Encoder.tla")), &mut |_| {
            None
        });
    assert!(matches!(
        encode(&obligations[23], "zenon"),
        Err(ObligationError::Prover(_))
    ));
}

fn get_isabelle_obligations(name: &str) -> Vec<PrintedObligation> {
    let fixtures = get_fixtures("isabelle-encoder");
    let source = if name == "TLAPS" {
        TLAPS_MODULE.to_owned()
    } else {
        read(&fixtures.join(format!("{name}.tla")))
    };
    get_module_obligations(name, source, &mut |used| {
        (used == "TLAPS").then(|| ObligationSource {
            file: "TLAPS.tla".to_owned(),
            source: TLAPS_MODULE.to_owned(),
        })
    })
}

#[test]
fn isabelle_theories_match_tlapm() {
    let fixtures = get_fixtures("isabelle-encoder");
    let mut theories: Vec<(String, String, usize)> = std::fs::read_dir(&fixtures)
        .expect("the fixtures exist")
        .filter_map(|entry| {
            let file = entry.ok()?.file_name().into_string().ok()?;
            let (name, id) = file.strip_suffix(".thy")?.rsplit_once('-')?;
            Some((file.clone(), name.to_owned(), id.parse().ok()?))
        })
        .collect();
    theories.sort();
    assert_eq!(theories.len(), 6);
    for (file, name, id) in theories {
        let obligations = get_isabelle_obligations(&name);
        let text = encode(find_obligation(&obligations, id), "isabelle")
            .unwrap_or_else(|error| panic!("{file}: {error}"));
        assert_eq!(
            normalize_theory(&text),
            normalize_theory(&read(&fixtures.join(&file))),
            "{file}"
        );
    }
}

#[test]
fn isabelle_expands_local_definitions_and_omits_temporal_quantifier_assumptions() {
    let obligations = get_module_obligations(
        "IsabelleShapes",
        r"---- MODULE IsabelleShapes ----
CONSTANT C
VARIABLE v
THEOREM Local == LET A(x) == <<x, C>>
                     B == A(C)
                 IN B = <<C, C>>
OBVIOUS
THEOREM Always == (\AA x : x = v)
OBVIOUS
THEOREM Eventually == (\EE x : x = v)
OBVIOUS
THEOREM InAssume == ASSUME (\AA x : x = v) PROVE v = C
OBVIOUS
===="
            .to_owned(),
        &mut |_| None,
    );
    let encode_theory = |id| encode(find_obligation(&obligations, id), "isabelle");
    let tuple = "<<(a_CONSTANTunde_Cunde_a), (a_CONSTANTunde_Cunde_a)>>";
    assert!(encode_theory(1).unwrap().contains(&format!(
        r#"shows "((({tuple}) = ({tuple})))"(is "PROP ?ob'1")"#
    )));
    for (id, operator) in [(2, r"\\AA"), (3, r"\\EE")] {
        assert_eq!(
            encode_theory(id),
            Err(ObligationError::prover(format!(
                "isabelle : unsupported operator {operator}"
            )))
        );
    }
    assert!(encode_theory(4).unwrap().contains(
        r#"(* omitted temporal assumption : \\AA *)
shows "(((a_VARIABLEunde_vunde_a) = (a_CONSTANTunde_Cunde_a)))"(is "PROP ?ob'4")"#,
    ));
}

#[test]
fn isabelle_fails_a_goal_with_a_set_of_several_bounds() {
    // tlapm leaves Isabelle part of a theory for it.
    let obligations = get_isabelle_obligations("Level_test");
    assert!(matches!(
        encode(find_obligation(&obligations, 1), "isabelle"),
        Err(ObligationError::Prover(_))
    ));
}

// The LS4 input for the obligation whose last hypothesis cites PTL.
fn get_ptl_input(theorem: &[&str]) -> Result<String, ObligationError> {
    let source = [
        "---- MODULE M ----",
        "EXTENDS Naturals",
        "PTL == TRUE (*{ by (prover: \"ls4\") }*)",
        "ExpandENABLED == TRUE (*{ by (prover: \"expandenabled\") }*)",
        "VARIABLE x",
        "vars == <<x>>",
        "Init == x = 0",
        "Next == x' = x + 1",
        "Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)",
        "Inv == x \\in Nat",
    ]
    .into_iter()
    .chain(theorem.iter().copied())
    .chain(["===="])
    .collect::<Vec<_>>()
    .join("\n");
    let obligations = get_module_obligations("M", source, &mut |_| None);
    let cited = obligations
        .iter()
        .find(|obligation| obligation.text().unwrap().contains("PTL \nPROVE"))
        .expect("an obligation cites PTL");
    encode(cited, "ls4")
}

#[test]
fn ptl_prints_the_ls4_input_tlapm_sends() {
    let input = get_ptl_input(&[
        "THEOREM Spec => []Inv",
        "<1>1. Init => Inv",
        "  BY DEF Init, Inv",
        "<1>2. Inv /\\ [Next]_vars => Inv'",
        "  BY DEF Inv, Next, vars",
        "<1>. QED  BY <1>1, <1>2, PTL DEF Spec",
    ]);
    assert_eq!(
        input.expect("the obligation encodes"),
        "not (((always (h8828a -> h2f89a)) & (always ((h2f89a & (hfc35e | h18388)) -> (next h2f89a))) & (always (cc | ~ cc)) -> (((h8828a & (always (hfc35e | h18388))) & ((sometime (always hc5714)) -> (always (sometime (hfc35e & (~ h18388)))))) -> (always h2f89a))))"
    );
}

#[test]
fn ptl_fails_a_step_whose_enabled_needs_a_hidden_definition() {
    // As tlapm's soundness check does.
    let input = get_ptl_input(&[
        "THEOREM ASSUME []ENABLED <<Next>>_vars PROVE Spec => []<><<Next>>_vars",
        "  BY ExpandENABLED, PTL DEF Spec",
    ]);
    assert!(matches!(input, Err(ObligationError::Prover(_))));
}

// The LS4 input of each theorem ptl.test.ts decides, as the TypeScript writes it, apart from the
// facts' times, which are tlapm's: a cited fact that is no fact or step of a proof takes the
// scope's time, so PTL under a fact that holds only now is TRUE that Prep.flatten drops rather than
// []TRUE, and a CASE's fact takes its own time, [] where it is constant.
#[test]
fn ptl_writes_the_inputs_the_typescript_decides() {
    let cases: [(&[&str], &str); 12] = [
        (
            &[
                "THEOREM Spec => []Inv",
                "<1>2. Inv /\\ [Next]_vars => Inv'",
                "  BY DEF Inv, Next, vars",
                "<1>. QED  BY <1>2, PTL DEF Spec",
            ],
            "not (((always ((h2f89a & (hfc35e | h18388)) -> (next h2f89a))) & (always (cc | ~ cc)) -> (((h8828a & (always (hfc35e | h18388))) & ((sometime (always hc5714)) -> (always (sometime (hfc35e & (~ h18388)))))) -> (always h2f89a))))",
        ),
        (
            &[
                "THEOREM Spec => (x = 0 ~> x = 2)",
                "<1>1. Spec => (x = 0 ~> x = 1)",
                "  OMITTED",
                "<1>2. Spec => (x = 1 ~> x = 2)",
                "  OMITTED",
                "<1>. QED  BY <1>1, <1>2, PTL",
            ],
            "not (((always (h94a4d -> (always (h4ca64 -> (sometime h7fe4a))))) & (always (h94a4d -> (always (h7fe4a -> (sometime hda924))))) & (always (cc | ~ cc)) -> (h94a4d -> (always (h4ca64 -> (sometime hda924))))))",
        ),
        (
            &[
                "THEOREM Spec => (x = 0 ~> x = 2)",
                "<1>1. Spec => (x = 0 ~> x = 1)",
                "  OMITTED",
                "<1>. QED  BY <1>1, PTL",
            ],
            "not (((always (h94a4d -> (always (h4ca64 -> (sometime h7fe4a))))) & (always (cc | ~ cc)) -> (h94a4d -> (always (h4ca64 -> (sometime hda924))))))",
        ),
        (
            &[
                "THEOREM ASSUME []ENABLED <<Next>>_vars PROVE Spec => []<><<Next>>_vars",
                "  BY PTL DEF Spec",
            ],
            "not (((always (always hc5714)) & (always (cc | ~ cc)) -> (((h8828a & (always (hfc35e | h18388))) & ((sometime (always hc5714)) -> (always (sometime (hfc35e & (~ h18388)))))) -> (always (sometime (hfc35e & (~ h18388)))))))",
        ),
        (
            &[
                "THEOREM ASSUME []<>ENABLED <<Next>>_vars PROVE Spec => []<><<Next>>_vars",
                "  BY PTL DEF Spec",
            ],
            "not (((always (always (sometime hc5714))) & (always (cc | ~ cc)) -> (((h8828a & (always (hfc35e | h18388))) & ((sometime (always hc5714)) -> (always (sometime (hfc35e & (~ h18388)))))) -> (always (sometime (hfc35e & (~ h18388)))))))",
        ),
        (
            &[
                "THEOREM ASSUME []<>ENABLED <<Next>>_vars PROVE SF_vars(Next) => []<><<Next>>_vars",
                "  BY PTL",
            ],
            "not (((always (always (sometime hc5714))) & (always (cc | ~ cc)) -> (((always (sometime hc5714)) -> (always (sometime (hfc35e & (~ h18388))))) -> (always (sometime (hfc35e & (~ h18388)))))))",
        ),
        (
            &["THEOREM ASSUME x = 1 PROVE x = 1", "  BY PTL"],
            "not ((h7fe4a -> h7fe4a))",
        ),
        (
            &["THEOREM ASSUME x = 1 PROVE 1 = x", "  BY PTL"],
            "not ((h7fe4a -> h344d6))",
        ),
        (
            &[
                "THEOREM ASSUME NEW CONSTANT c, c = 1 PROVE [](c = 1)",
                "  BY PTL",
            ],
            "not (((always h38dda) & (always (cc | ~ cc)) -> (always h38dda)))",
        ),
        (
            &["THEOREM ASSUME x = 1 PROVE [](x = 1)", "  BY PTL"],
            "not ((h7fe4a -> (always h7fe4a)))",
        ),
        (
            &[
                "THEOREM TRUE",
                "<1>. DEFINE P(T) == T # {}",
                "<1>1. ASSUME NEW T, P(T) PROVE T = T",
                "  <2>1. CASE T = {}",
                "    OMITTED",
                "  <2>2. CASE ~(T = {})",
                "    OMITTED",
                "  <2>. QED  BY <2>1, <2>2, PTL",
                "<1>. QED  OBVIOUS",
            ],
            "not ((((always hbe322) -> haf23d) & ((always (~ hbe322)) -> haf23d) -> haf23d))",
        ),
        (
            &[
                "THEOREM ASSUME NEW T PROVE T = T",
                "<1>1. CASE T = {}",
                "  OMITTED",
                "<1>2. CASE ~(T = {})",
                "  OMITTED",
                "<1>. QED  BY <1>1, <1>2, PTL",
            ],
            "not (((always ((always hbe322) -> haf23d)) & (always ((always (~ hbe322)) -> haf23d)) & (always (cc | ~ cc)) -> haf23d))",
        ),
    ];
    for (theorem, expected) in cases {
        assert_eq!(
            get_ptl_input(theorem).expect("the obligation encodes"),
            expected,
            "{theorem:?}"
        );
    }
}

fn encode_fixture(name: &str, id: usize, prover: &str) -> String {
    let directory = get_fixtures("prove");
    let load = |module: &str| {
        let path = directory.join(format!("{module}.tla"));
        path.exists().then(|| read(&path))
    };
    let source = load(name).unwrap_or_default();
    let obligations = get_module_obligations(name, source, &mut |module| {
        load(module)
            .or_else(|| (module == "TLAPS").then(|| TLAPS_MODULE.to_owned()))
            .map(|source| ObligationSource {
                file: format!("{module}.tla"),
                source,
            })
    });
    encode(find_obligation(&obligations, id), prover).expect("the obligation encodes")
}

// tlapm's comments name its version and the obligation, so only the commands are compared.
fn encode_smt_fixture(name: &str, id: usize) -> String {
    collapse_whitespace(&remove_line_comments(&encode_fixture(name, id, "smt")))
}

#[test]
fn smt_encodes_an_action_with_an_if_and_a_primed_variable() {
    let expected = read(&get_fixtures("prove").join("HourClock_proof-6.smt"));
    assert_eq!(
        encode_smt_fixture("HourClock_proof", 6),
        collapse_whitespace(&remove_line_comments(&expected))
    );
}

#[test]
fn smt_flattens_functions_and_shares_the_ones_with_the_same_body() {
    let expected = read(&get_fixtures("prove").join("Simple_proof-7.smt"));
    assert_eq!(
        encode_smt_fixture("Simple_proof", 7),
        collapse_whitespace(&remove_line_comments(&expected))
    );
}

// Prep's cvc3_solve, yices_solve and verit_solve print the obligation as smt_solve does
// (Smtlib.pp_print_obligation), which sets veriT's logic to UFLIA, and none writes Z3's budget.
#[test]
fn the_other_solvers_receive_the_smt_text_under_their_logic() {
    let encode = |prover: &str| encode_fixture("Simple_proof", 7, prover);
    let smt = encode("smt");
    let problem = smt
        .strip_prefix("(set-option :rlimit ")
        .and_then(|budgeted| budgeted.split_once('\n'))
        .map_or(smt.as_str(), |(_, problem)| problem);
    assert!(problem.starts_with("(set-logic UFNIA)\n"));
    for prover in ["cvc3", "yices"] {
        assert_eq!(encode(prover), problem);
    }
    assert_eq!(
        encode("verit"),
        problem.replacen("(set-logic UFNIA)", "(set-logic UFLIA)", 1)
    );
}

#[test]
fn an_unknown_prover_has_no_encoder() {
    let obligations = get_isabelle_obligations("Level_test");
    let error = encode(&obligations[0], "zipper").expect_err("no zipper backend");
    assert_eq!(error.name(), "TlaUnsupportedError");
    assert_eq!(error.message(), "the zipper backend");
}

// tlapm's Prep.compute_meth fails a prover it does not know with "Unknown prover", whatever the
// name, as a method error that names where the pragma is; the TypeScript looked names up in an
// object and took `constructor` for a prover.
#[test]
fn a_prover_named_like_an_object_property_is_unknown() {
    let source = [
        "---- MODULE M ----",
        "EXTENDS TLAPS",
        "CONSTANT c",
        "P1 == TRUE (*{ by (prover:\"constructor\") }*)",
        "THEOREM c = c BY P1",
        "====",
    ]
    .join("\n");
    let obligations = get_module_obligations("M", source, &mut |name| {
        (name == "TLAPS").then(|| ObligationSource {
            file: "TLAPS.tla".to_owned(),
            source: TLAPS_MODULE.to_owned(),
        })
    });
    let error = encode(&obligations[0], "smt").expect_err("an unknown prover");
    assert_eq!(error.name(), "TlaMethodError");
    assert_eq!(error.message(), "Unknown prover: constructor");
}

// Operators named like an object's properties are ordinary operators, as in tlapm.
#[test]
fn an_operator_named_like_an_object_property_encodes() {
    for (name, smt_name) in [
        ("constructor", "constructor"),
        ("hasOwnProperty", "hasOwnProperty"),
        ("valueOf", "valueOf"),
        ("toString", "toString"),
        ("__proto__", "____proto____"),
    ] {
        let source =
            format!("---- MODULE M ----\nCONSTANT {name}\nTHEOREM {name} = {name} OBVIOUS\n====");
        let obligations = get_module_obligations("M", source, &mut |_| None);
        let text = encode(&obligations[0], "smt").unwrap_or_else(|error| panic!("{name}: {error}"));
        assert!(
            text.contains(&format!("(declare-fun smt__CONSTANT__{smt_name}__ () Idv)")),
            "{name}: {text}"
        );
    }
}

// Expr.Anon asserts that a variable takes no arguments (`e_anon.ml`, line 224), which tlapm
// reports as a bug in itself.
#[test]
fn an_applied_variable_is_tlapm_bug() {
    let result = get_obligations(
        &[ObligationSource {
            file: "M.tla".to_owned(),
            source: "---- MODULE M ----\nVARIABLE x\nTHEOREM x(1) = 1 OBVIOUS\n====\n".to_owned(),
        }],
        &mut |_| None,
        None,
        &mut |_| {},
    );
    assert!(
        matches!(
            &result,
            Err(ObligationError::Proof { exception, .. })
                if exception == "File \"src/expr/e_anon.ml\", line 224, characters 24-30: Assertion failed"
        ),
        "{result:?}"
    );
}

// Instantiation doesn't distribute over ENABLED, so not over WF and SF: Module.Elab lambdifies
// an instancee's definitions with each fairness operator expanded to its ENABLED form first
// (`Expr.Action.lambdify`), so I!Fair and the ENABLED of I!En are one lambdified operator, which
// PTL relates.
#[test]
fn an_instanced_fairness_is_lambdified_through_its_enabled() {
    let inner = "---- MODULE Inner ----\nEXTENDS Integers\nVARIABLES x, y\nNext == x' = x + 1 /\\ y' = y - 1\nvars == <<x, y>>\nEn == ENABLED <<Next>>_vars\nFair == WF_vars(Next)\n====\n";
    let main = "---- MODULE M ----\nEXTENDS Integers, TLAPS\nVARIABLE z\nI == INSTANCE Inner WITH x <- z, y <- z\nTHEOREM I!Fair <=> (<>[]I!En => []<><<I!Next>>_(I!vars))\nBY PTL DEF I!Fair, I!En\n====\n";
    let obligations = get_module_obligations("M", main.to_owned(), &mut |name| match name {
        "Inner" => Some(ObligationSource {
            file: "Inner.tla".to_owned(),
            source: inner.to_owned(),
        }),
        "TLAPS" => Some(ObligationSource {
            file: "TLAPS.tla".to_owned(),
            source: TLAPS_MODULE.to_owned(),
        }),
        _ => None,
    });
    let cited = obligations
        .iter()
        .find(|obligation| obligation.text().unwrap().contains("PTL \nPROVE"))
        .expect("an obligation cites PTL");
    let text = cited.text().unwrap();
    assert!(
        text.matches("?EnabledWrapper(LAMBDA").count() == 2 && !text.contains("WF_"),
        "{text}"
    );
    println!(
        "LS4: {}",
        collapse_whitespace(&encode(cited, "ls4").expect("the obligation encodes"))
    );
    println!("TEXT: {text}");
}

#[test]
fn smt_prints_multiargument_projections_in_the_outer_let_context() {
    let source = [
        "---- MODULE M ----",
        "EXTENDS TLAPS",
        "g == [<<ab, c>> \\in {1} \\X {4}, <<a, bc>> \\in {2} \\X {3} |-> ab]",
        "THEOREM g[<<<<1, 4>>, <<2, 3>>>>] = 1",
        "BY SMT DEF g",
        "k == [<<m, n>> \\in {1} \\X {2} |-> m]",
        "THEOREM k[<<1, 2>>] = 1",
        "BY SMT DEF k",
        "h == [a, b, c \\in {1} |-> a]",
        "THEOREM h[1, 1, 1] = 1",
        "BY SMT DEF h",
        "====",
    ]
    .join("\n");
    let obligations = get_module_obligations("M", source, &mut |module| {
        (module == "TLAPS").then(|| ObligationSource {
            file: "TLAPS.tla".to_owned(),
            source: TLAPS_MODULE.to_owned(),
        })
    });
    let text = encode(find_obligation(&obligations, 1), "smt").unwrap();
    assert!(text.contains(concat!(
        "(let ((smt__CONSTANT__fcnpound__a__ (smt__TLA____Cast__Int smt__x smt__TLA____IntLit__1)) ",
        "(smt__CONSTANT__fcnpound__ab__ (smt__TLA____FunApp smt__x smt__TLA____IntLit__1))) ",
        "(smt__TLA____FunApp smt__CONSTANT__fcnpound__ab__ (smt__TLA____Cast__Int 1)))"
    )), "{text}");
    let single = encode(find_obligation(&obligations, 3), "smt").unwrap();
    assert!(!single.contains("(let "));
    assert_eq!(
        encode(find_obligation(&obligations, 5), "smt"),
        Err(ObligationError::prover("nth"))
    );
}

#[test]
fn multiargument_functions_keep_tlapms_indices_for_outer_references() {
    let module = r#"---- MODULE M ----
EXTENDS TLAPS
VARIABLES v, w
f == [a, b \in {1} |-> v]
g == [a, b \in {1} |-> v']
THEOREM f[1,1] = v BY SMT DEF f
THEOREM g[1,1] = v' BY SMT DEF g
===="#;
    let obligations = get_module_obligations("M", module.into(), &mut |name| {
        (name == "TLAPS").then(|| ObligationSource {
            file: "TLAPS.tla".into(),
            source: TLAPS_MODULE.into(),
        })
    });
    for (id, printed_body) in [(1, "smt__VARIABLE__v____prime"), (3, "smt__VARIABLE__w__")] {
        let text = encode(find_obligation(&obligations, id), "smt").unwrap();
        let binding_end = format!("smt__x smt__TLA____IntLit__1))) {printed_body})");
        assert!(text.contains(&binding_end), "{text}");
    }
}

#[test]
fn smt_expands_instances_pragmas_and_named_facts_before_encoding() {
    let module = r#"---- MODULE Defs ----
---- MODULE Inner ----
CONSTANT C
Alias == C
====
CONSTANT X, Y
I == INSTANCE Inner WITH C <- X
ASSUME A == X = Y
Solver == TRUE (*{ by (prover:"smt3") }*)
THEOREM (I!Alias = Y) \/ (X # X) BY A, Solver DEF I!Alias
===="#;
    let obligations = get_module_obligations("Defs", module.into(), &mut |_| None);
    let encoded = encode(find_obligation(&obligations, 1), "smt").unwrap();
    assert_eq!(
        encoded,
        concat!(
            "(set-logic UFNIA)\n(declare-sort Idv 0)\n",
            "(declare-fun smt__CONSTANT__X__ () Idv)\n(declare-fun smt__CONSTANT__Y__ () Idv)\n",
            "(assert (= smt__CONSTANT__X__ smt__CONSTANT__Y__))\n",
            "(assert (! (not (or (= smt__CONSTANT__X__ smt__CONSTANT__Y__) ",
            "(distinct smt__CONSTANT__X__ smt__CONSTANT__X__))) :named |Goal|))\n(check-sat)\n(exit)"
        )
    );
}

#[test]
fn multiargument_function_bodies_can_shift_onto_an_anonymous_fact() {
    let module = r#"---- MODULE M ----
CONSTANT S
ASSUME A == S = S
THEOREM [x, y \in S |-> S] = S BY A
===="#;
    let obligations = get_module_obligations("M", module.into(), &mut |_| None);
    let script = encode(find_obligation(&obligations, 1), "smt").unwrap();
    assert!(
        script.contains(concat!(
            "(let ((smt__CONSTANT__y__ (smt__TLA____Cast__Int smt__x smt__TLA____IntLit__1)) ",
            "(smt__CONSTANT__x__ (smt__TLA____FunApp smt__x smt__TLA____IntLit__1))) smt___34)"
        )),
        "{script}"
    );

    let module = r#"---- MODULE M ----
CONSTANT S
THEOREM ASSUME NEW T \in S, [z \in S |-> z] = T PROVE [x,y \in T |-> T] = S OBVIOUS
===="#;
    let obligations = get_module_obligations("M", module.into(), &mut |_| None);
    let script = encode(find_obligation(&obligations, 1), "smt").unwrap();
    assert!(
        script.contains("smt__x smt__TLA____IntLit__1))) smt__TLA____FunFcn__flatnd__1)"),
        "{script}"
    );

    let module = r#"---- MODULE M ----
CONSTANT S, Op(_)
ASSUME A == Op(S) = S
THEOREM [x, y \in S |-> Op(S)] = S BY A
===="#;
    let obligations = get_module_obligations("M", module.into(), &mut |_| None);
    assert_eq!(
        encode(find_obligation(&obligations, 1), "smt"),
        Err(ObligationError::prover(
            "Encode.Flatten: Missing type annotation on '??? FACT ???'"
        ))
    );
}

#[test]
fn labeled_sequent_hypothesis_matches_tlapm() {
    let module = r#"---- MODULE Labeled ----
CONSTANT P(_), Q(_)
THEOREM ASSUME rule :: ASSUME NEW x, P(x) PROVE Q(x),
               NEW y, P(y)
        PROVE Q(y)
OBVIOUS
===="#;
    let obligations = get_module_obligations("Labeled", module.into(), &mut |_| None);
    let [obligation] = obligations.as_slice() else {
        panic!("expected one obligation")
    };
    assert_eq!(
        obligation.text().unwrap(),
        "ASSUME NEW CONSTANT P(_),\n       NEW CONSTANT Q(_),\n       rule::ASSUME NEW CONSTANT x,\n                    P(x) \n             PROVE  Q(x) ,\n       NEW CONSTANT y,\n       P(y) \nPROVE  Q(y)\n"
    );
}

#[test]
fn distinguishes_literal_spellings_in_strings_and_record_fields() {
    let source = r#"---- MODULE EscapedSymbols ----
EXTENDS TLAPS
THEOREM "plussign_" # "+" /\ [plussign_ |-> "+"].plussign_ = "+" BY SMT
THEOREM "plussign_" = "+" BY SMT
====
"#;
    let obligations = get_module_obligations("EscapedSymbols", source.into(), &mut |name| {
        (name == "TLAPS").then(|| ObligationSource {
            file: "TLAPS.tla".into(),
            source: TLAPS_MODULE.into(),
        })
    });
    for (id, expected) in [
        (1, include_str!("fixtures/escaped-symbols.smt2")),
        (3, include_str!("fixtures/distinct-strings.smt2")),
    ] {
        let actual = encode(find_obligation(&obligations, id), "smt").unwrap();
        assert_eq!(actual, expected.trim_end());
    }
}

#[test]
fn fof_methods_share_case_numbering_with_z3() {
    let module = r#"---- MODULE Fof ----
EXTENDS Integers
CONSTANT p, x
Sp == TRUE (*{ by (prover:"spass") }*)
E == TRUE (*{ by (prover:"tptp") }*)
THEOREM (CASE p -> x) = x BY Sp
THEOREM (CASE p -> x) = x + 2 - (-x) BY E
THEOREM (CASE p -> x) = x \div 4 OBVIOUS
===="#;
    let obligations = get_module_obligations("Fof", module.into(), &mut |_| None);
    let mut session = EncodingSession::default();
    let mut ship = |id, method| {
        encode_for_backend(find_obligation(&obligations, id), method, &mut session).unwrap()
    };
    let spass = ship(1, "spass");
    assert!(spass.starts_with("%% Proof obligation:\n%%\t"));
    assert!(spass.contains("(declare-fun smt__TLA____Anon__incomplete__case__error__1 () Idv)"));
    let tptp = ship(3, "tptp");
    assert!(tptp.starts_with("%  Proof obligation:\n% \t"));
    let (_, script) = tptp.split_once(";; Proof obligation #3\n\n").unwrap();
    assert_eq!(
        script,
        include_str!("fixtures/fof-arithmetic.smt2").trim_end()
    );
    let smt = ship(5, "z3");
    assert!(smt.contains("(declare-fun smt__TLA____Anon__incomplete__case__error__3 () Idv)"));
    assert!(smt.contains("(smt__TLA____Cast__Int 4)"));
    assert_eq!(session.case_errors, 3);
}

#[test]
fn fof_declares_only_arithmetic_symbols_collected_before_axiomatization() {
    let module = r#"---- MODULE M ----
EXTENDS Integers
CONSTANT S, x
THEOREM [a,b \in S |-> a] = x OBVIOUS
THEOREM 2 \div x = 4 OBVIOUS
===="#;
    let obligations = get_module_obligations("M", module.into(), &mut |_| None);
    let product = encode(&obligations[0], "spass").unwrap();
    for index in [1, 2] {
        assert!(product.contains(&format!(
            "(declare-fun smt__TLA____TIntLit__{index} () Int)"
        )));
        assert!(product.contains(&format!(
            "(smt__TLA____Cast__Int smt__TLA____TIntLit__{index})"
        )));
    }
    let quotient = encode(&obligations[1], "tptp").unwrap();
    assert!(quotient.contains("(declare-fun smt__TLA____TIntQuotient (Int Int) Int)"));
    assert!(quotient.contains("(=> (> smt__y 0)"));
}
