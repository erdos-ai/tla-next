//! What SANY prints for a small spec. `scripts/front-differential.ts sany-text` holds the Rust text
//! to the TypeScript one on every corpus spec.

use std::collections::BTreeMap;
use std::path::Path;

use tla_front::TlcVersion;
use tla_front::errors::FrontError;
use tla_front::report::{ModuleOrigin, REPORT_STACK_BYTES, ReportOptions, SanyText, get_sany_text};

/// What SANY prints for the root module `source`, named Main, with no other files.
fn get_text(name: &str, source: &str) -> String {
    get_report(name, source).expect("a text").text
}

fn get_report(name: &str, source: &str) -> Result<SanyText, FrontError> {
    get_report_with_files(name, source, &[])
}

fn get_report_in(name: &str, source: &str, version: TlcVersion) -> Result<SanyText, FrontError> {
    get_report_with(name, source, &[], version)
}

/// What SANY prints for the root module `source`, named Main, with the modules `files`.
fn get_report_with_files(
    name: &str,
    source: &str,
    files: &[(&str, &str)],
) -> Result<SanyText, FrontError> {
    get_report_with(name, source, files, TlcVersion::Master)
}

fn get_report_with(
    name: &str,
    source: &str,
    files: &[(&str, &str)],
    version: TlcVersion,
) -> Result<SanyText, FrontError> {
    get_report_called(name, source, files, version, None)
}

fn get_report_called(
    name: &str,
    source: &str,
    files: &[(&str, &str)],
    version: TlcVersion,
    sany_callers: Option<&[&str]>,
) -> Result<SanyText, FrontError> {
    let directory =
        std::env::temp_dir().join(format!("tla-front-report-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let spec_path = directory.join("Main.tla");
    std::fs::write(&spec_path, source).expect("a spec");
    let text = get_sany_text(
        &spec_path,
        &ReportOptions {
            version,
            file_name: None,
            load_module: &|name| {
                files
                    .iter()
                    .find(|file| file.0 == name)
                    .map(|file| file.1.to_owned())
            },
            describe_file: &|name, origin| Ok(format!("{name} {origin:?}")),
            root_extendees: &[],
            is_xml_export: false,
            lint_codes: Default::default(),
            phases: Default::default(),
            sany_callers,
        },
    );
    std::fs::remove_dir_all(&directory).expect("a removed directory");
    text
}

// tests/recursive-shapes: RECURSIVE declarations at module level, in a LET and in a LET
// within a definition of another, against everything else that can bind or name what they declare.
// The front end writes SANY's report of each: linking derives the messages of the shapes
// src/recursive.rs follows, and SANY's generator those of the others. `grid.json` records what
// TLC at d8fb231 prints for each.
#[test]
fn reports_every_recursive_shape_as_sany_does() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/recursive-shapes");
    let recordings = get_recordings(include_str!(
        "../../../../tests/conformance/sany-stdout/grid.json"
    ));
    let mut paths: Vec<_> = std::fs::read_dir(&directory)
        .expect("the grid")
        .map(|entry| entry.expect("an entry").path())
        .collect();
    paths.sort();
    assert_eq!(paths.len(), recordings.len());
    for path in paths {
        let name = path
            .file_stem()
            .and_then(|stem| stem.to_str())
            .expect("a name");
        let report = get_sany_text(
            &path,
            &ReportOptions {
                version: TlcVersion::Master,
                file_name: None,
                load_module: &|module| {
                    std::fs::read_to_string(directory.join(format!("{module}.tla"))).ok()
                },
                describe_file: &|module, origin| match origin {
                    ModuleOrigin::Standard => Ok(format!("/tmp/tlc-_/{module}.tla")),
                    ModuleOrigin::File | ModuleOrigin::RootFile => Ok(format!("{module}.tla")),
                },
                root_extendees: &[],
                is_xml_export: false,
                lint_codes: Default::default(),
                phases: Default::default(),
                sany_callers: None,
            },
        )
        .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        let recording = &recordings[&format!("recursive-shapes/{name}")];
        let sany_lines: Vec<&str> = recording
            .lines()
            .skip_while(|line| !line.starts_with("Running "))
            .skip(1)
            .take_while(|line| !line.starts_with("Starting... ") && !line.starts_with("Error: "))
            .collect();
        assert_eq!(
            report.text,
            format!("{}\n", sany_lines.join("\n")),
            "{name}"
        );
        assert_eq!(
            report.is_failed,
            recording.starts_with("exit 150\n"),
            "{name}"
        );
    }
}

/// The lines of SANY's report in a recording of TLC's run, after TLC's banner and before it
/// starts or fails.
fn get_recorded_report(recording: &str) -> String {
    let lines: Vec<&str> = recording
        .lines()
        .skip_while(|line| !line.starts_with("Running "))
        .skip(1)
        .take_while(|line| !line.starts_with("Starting... ") && !line.starts_with("Error: "))
        .collect();
    format!("{}\n", lines.join("\n"))
}

// Cases of SANY's report that the TypeScript report's tests held, each a directory of modules with
// the root module and TLC's version in `case.json`. `report-cases.json` records what TLC prints for
// each, TLC 1.7.4's in `report-cases-174.json`; the front end writes it or declines it for the
// reason the case gives.
#[test]
fn reports_each_recorded_case_as_sany_does_or_declines() {
    let mut recordings = get_recordings(include_str!(
        "../../../../tests/conformance/sany-stdout/report-cases.json"
    ));
    recordings.extend(get_recordings(include_str!(
        "../../../../tests/conformance/sany-stdout/report-cases-174.json"
    )));
    check_recorded_cases("report-cases", &recordings);
}

// tests/sany-cases: the specs that adversarial runs against TLC at d8fb231 found the report of
// SANY's parsing and semantic analysis wrong or declining for, each a directory as report-cases'
// are, whose `case.json` names TLC's default mode where TLC ran without -noGenerateSpecTE and so
// adds _TLCTrace to the root module's EXTENDS. `sany-cases.json` records what TLC prints for
// each; the front end writes it or declines it for the reason the case gives.
#[test]
fn reports_each_adversarial_case_as_sany_does_or_declines() {
    let recordings = get_recordings(include_str!(
        "../../../../tests/conformance/sany-stdout/sany-cases.json"
    ));
    check_recorded_cases("sany-cases", &recordings);
}

/// Checks the front end's report of each case of `tests/<cases>` against `recordings`, keyed
/// `<cases>/<case>`: the same text, or, where `case.json` gives the reason the front end declines
/// it for (`declines`), that decline.
fn check_recorded_cases(cases: &str, recordings: &BTreeMap<String, String>) {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(REPORT_STACK_BYTES)
            .spawn_scoped(scope, || check_recorded_cases_here(cases, recordings))
            .expect("a thread for the reports")
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
    });
}

fn check_recorded_cases_here(cases: &str, recordings: &BTreeMap<String, String>) {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join(cases);
    let mut paths: Vec<_> = std::fs::read_dir(&directory)
        .expect("the cases")
        .map(|entry| entry.expect("an entry").path())
        .collect();
    paths.sort();
    assert_eq!(paths.len(), recordings.len());
    let mut wrong = Vec::new();
    for case in paths {
        let name = case
            .file_name()
            .and_then(|name| name.to_str())
            .expect("a name")
            .to_owned();
        let description = std::fs::read_to_string(case.join("case.json")).expect("a case");
        let field = |key: &str| {
            let start = description.find(&format!("\"{key}\": \""))? + key.len() + 5;
            Some(
                description[start..start + description[start..].find('"').expect("an end")]
                    .to_owned(),
            )
        };
        let root = field("root").expect("a root");
        let version = match field("version").as_deref() {
            Some("1.7.4") => TlcVersion::V1_7_4,
            _ => TlcVersion::Master,
        };
        let root_extendees: &[&str] = if field("mode").as_deref() == Some("default") {
            &["_TLCTrace"]
        } else {
            &[]
        };
        let report = get_sany_text(
            &case.join(format!("{root}.tla")),
            &ReportOptions {
                version,
                file_name: None,
                // TLC decodes a file's malformed UTF-8 to replacement characters.
                load_module: &|module| {
                    std::fs::read(case.join(format!("{module}.tla")))
                        .ok()
                        .map(|bytes| String::from_utf8_lossy(&bytes).into_owned())
                },
                describe_file: &|module, origin| match origin {
                    ModuleOrigin::Standard => Ok(format!("/tmp/tlc-_/{module}.tla")),
                    ModuleOrigin::File | ModuleOrigin::RootFile => Ok(format!("{module}.tla")),
                },
                root_extendees,
                is_xml_export: false,
                lint_codes: Default::default(),
                phases: Default::default(),
                sany_callers: None,
            },
        );
        let expected = get_recorded_report(&recordings[&format!("{cases}/{name}")]);
        let declines = field("declines");
        match report {
            Ok(report) if declines.is_none() && report.text == expected => {}
            Err(FrontError::NotYet(reason)) if declines.as_ref() == Some(&reason) => {}
            Ok(report) => wrong.push(format!("{name}: wrote\n{}\nnot\n{expected}", report.text)),
            Err(error) => wrong.push(format!("{name}: {error:?}")),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// The recorded output of each spec in a JSON object of strings, as `sany-corpus.ts` writes it.
fn get_recordings(json: &str) -> BTreeMap<String, String> {
    let mut strings = Vec::new();
    let mut characters = json.chars();
    while let Some(character) = characters.next() {
        if character != '"' {
            continue;
        }
        let mut string = String::new();
        while let Some(character) = characters.next() {
            match character {
                '"' => break,
                '\\' => match characters.next().expect("an escape") {
                    'n' => string.push('\n'),
                    't' => string.push('\t'),
                    'u' => {
                        let code: String = characters.by_ref().take(4).collect();
                        let unit = u32::from_str_radix(&code, 16).expect("a code unit");
                        string.push(char::from_u32(unit).expect("a character"));
                    }
                    other => string.push(other),
                },
                other => string.push(other),
            }
        }
        strings.push(string);
    }
    strings
        .chunks(2)
        .map(|pair| (pair[0].clone(), pair[1].clone()))
        .collect()
}

#[test]
fn reports_a_missing_module_in_the_module_that_names_it() {
    assert_eq!(
        get_text("missing", "---- MODULE Main ----\nEXTENDS Gone\n====\n"),
        "Parsing file Main File\n\nFatal errors while parsing TLA+ spec in file Main\n\nIn module Main\n\nCannot find source file for module Gone imported in module Main.\n*** Errors: 1\n\nIn module Main\n\nCannot find source file for module Gone imported in module Main.\n\n\n\n"
    );
}

#[test]
fn reprints_every_error_so_far_after_each_module() {
    assert_eq!(
        get_text(
            "errors",
            "---- MODULE Main ----\nEXTENDS Lib\nAlso == Missing\n====\n---- MODULE Lib ----\nFoo == Undefined\n====\n"
        ),
        "Parsing file Main File\nParsing file Lib RootFile\nSemantic processing of module Lib\nSemantic errors:\n\n*** Errors: 1\n\nline 2, col 8 to line 2, col 16 of module Lib\n\nUnknown operator: `Undefined'.\n\n\nSemantic processing of module Main\nSemantic errors:\n\n*** Errors: 2\n\nline 2, col 8 to line 2, col 16 of module Lib\n\nUnknown operator: `Undefined'.\n\n\nline 3, col 9 to line 3, col 15 of module Main\n\nUnknown operator: `Missing'.\n\n\n"
    );
}

#[test]
fn warns_of_a_field_named_like_a_declaration_unless_a_field_is_built_from_one() {
    assert_eq!(
        get_text(
            "lint",
            "---- MODULE Main ----\nVARIABLE x, y\nA == [x |-> 1]\nB == [y |-> y, z |-> 2]\n====\n"
        ),
        "Parsing file Main File\nSemantic processing of module Main\nLinting of module Main\nline 3, col 7 to line 3, col 7 of module Main\n\nThe field name \"x\" in the record constructor is identical to the existing definition or declaration\nnamed x, located at line 2, col 10 to line 2, col 10 of module Main.\nThe field in the record will not take the value of the x definition or declaration.\nIn TLA+, field names in records are strings, regardless of any similarly named declarations or definitions.\nTherefore, DOMAIN [x |-> ...] = {\"x\"} holds true.\n\n\n\n"
    );
}

#[test]
fn reads_each_module_once_where_one_is_missing_and_none_holds_an_inner_module() {
    let count_reads = |extended: &str| {
        let reads = std::cell::RefCell::new(Vec::new());
        let text = tla_front::report::get_sany_text_of(
            "Main",
            "---- MODULE Main ----\nEXTENDS A, Missing\n====",
            &ReportOptions {
                version: TlcVersion::Master,
                file_name: None,
                load_module: &|name| {
                    reads.borrow_mut().push(name.to_owned());
                    (name == "A").then(|| extended.to_owned())
                },
                describe_file: &|name, origin| Ok(format!("{name} {origin:?}")),
                root_extendees: &[],
                is_xml_export: false,
                lint_codes: Default::default(),
                phases: Default::default(),
                sany_callers: None,
            },
        )
        .expect("a text")
        .text;
        assert!(
            text.contains("Cannot find source file for module Missing imported in module Main.")
        );
        reads.into_inner()
    };
    assert_eq!(
        count_reads("---- MODULE A ----\n====").len(),
        2,
        "nothing to bind"
    );
    assert!(
        count_reads("---- MODULE A ----\n---- MODULE Inner ----\n====\n====").len() > 2,
        "SANY may bind a name to the inner module"
    );
}

#[test]
fn names_each_module_sany_parses_analyzes_and_lints() {
    assert_eq!(
        get_text(
            "accepted",
            "---- MODULE Main ----\nEXTENDS Naturals\nC == INSTANCE Counter\nx == C!y + 1\n====\n---- MODULE Counter ----\ny == 2\n====\n"
        ),
        "Parsing file Main File\nParsing file Naturals Standard\nParsing file Counter RootFile\nSemantic processing of module Naturals\nSemantic processing of module Counter\nSemantic processing of module Main\nLinting of module Counter\nLinting of module Main\n"
    );
}

#[test]
fn reports_the_arity_of_an_operator_substituted_explicitly_and_implicitly() {
    // TLC's tla2sany error corpus, E4243_1_Required_0_Provided_Test: SANY's selector rejects an
    // explicit substitute, so it reports the substitution in the builtins' module; an implicit
    // one it reports at the INSTANCE, as TLC at d8fb231 does.
    let inner = "---- MODULE Inner ----\nCONSTANT F(_)\n====\n";
    let explicit = get_text(
        "explicit",
        &format!("---- MODULE Main ----\n{inner}op == 0\nINSTANCE Inner WITH F <- op\n====\n"),
    );
    assert!(
        explicit.ends_with("*** Errors: 2\n\nline 6, col 26 to line 6, col 27 of module Main\n\nExpected arity 1 but found operator of arity 0.\n\n\nIn module --TLA+ BUILTINS--\n\nAn operator must be substituted for symbol 'F', and it must have arity 1.\n\n\n"),
        "{explicit}"
    );
    let implicit = get_text(
        "implicit",
        &format!("---- MODULE Main ----\n{inner}F == 0\nINSTANCE Inner\n====\n"),
    );
    assert!(
        implicit.ends_with("*** Errors: 1\n\nline 6, col 1 to line 6, col 14 of module Main\n\nAn operator must be substituted for symbol 'F', and it must have arity 1.\n\n\n"),
        "{implicit}"
    );
}

#[test]
fn reports_a_named_step_of_an_implicit_level_as_a_semantic_error() {
    // TLC's tla2sany error corpus, E4350_Plus_Test.
    let text = get_text(
        "named",
        "---- MODULE Main ----\nTHEOREM TRUE\nPROOF\n<+>a. QED\n====\n",
    );
    assert!(
        text.ends_with("Semantic errors:\n\n*** Errors: 1\n\nline 4, col 1 to line 4, col 5 of module Main\n\n<*> and <+> cannot be used for a named step.\n\n\n"),
        "{text}"
    );
}

// SANY's corpus E4333_Theorem_Test: `processTheorem` begins a label scope only for a named
// theorem, and a labeled ASSUME/PROVE is a label.
#[test]
fn reports_a_labeled_assume_prove_of_an_unnamed_theorem() {
    assert_eq!(
        get_text(
            "unnamed",
            "---- MODULE Main ----\nTHEOREM ASSUME inner :: ASSUME TRUE PROVE TRUE PROVE TRUE\n====\n",
        ),
        "Parsing file Main File\nSemantic processing of module Main\nSemantic errors:\n\n*** Errors: 1\n\nline 2, col 16 to line 2, col 46 of module Main\n\nLabel not in definition or proof step.\n\n\n"
    );
}

#[test]
fn declines_a_module_of_the_community_modules_tlc_bundles() {
    // TLC's jar finds IOUtils in its CommunityModules, which the front end doesn't have; another
    // module it can't find is SANY's error.
    let bundled = get_report("bundled", "---- MODULE Main ----\nEXTENDS IOUtils\n====\n");
    assert!(matches!(bundled, Err(FrontError::NotYet(_))));
    let missing = get_text(
        "unbundled",
        "---- MODULE Main ----\nEXTENDS NoSuchModule\n====\n",
    );
    assert!(
        missing
            .contains("Cannot find source file for module NoSuchModule imported in module Main."),
        "{missing}"
    );
}

// SANY's error corpus E4203 and E4204: `selectorToNode` checks an INSTANCE's arguments, then that
// the name selects an operator of it.
#[test]
fn reports_an_instance_named_as_an_expression() {
    assert_eq!(
        get_text(
            "instance",
            "---- MODULE Main ----\nI == INSTANCE Naturals\nJ(x) == INSTANCE Naturals\nA == I\nB == J(1, 2)\nC == J\n====\n"
        ),
        "Parsing file Main File\nParsing file Naturals Standard\nSemantic processing of module Naturals\nSemantic processing of module Main\nSemantic errors:\n\n*** Errors: 3\n\nline 4, col 6 to line 4, col 6 of module Main\n\nOperator name I is incomplete.\n\n\nline 5, col 7 to line 5, col 12 of module Main\n\nThe operator J requires 1 arguments.\n\n\nline 6, col 6 to line 6, col 6 of module Main\n\nThe operator J requires 1 arguments.\n\n\n"
    );
    // With as many arguments as it takes, SANY generates them before it finds the name incomplete,
    // as TLC at d8fb231 prints for this spec.
    assert_eq!(
        get_text(
            "instance-arguments",
            "---- MODULE Main ----\nJ(x) == INSTANCE Naturals\nA == J(Missing)\n====\n",
        ),
        "Parsing file Main File\nParsing file Naturals Standard\nSemantic processing of module Naturals\nSemantic processing of module Main\nSemantic errors:\n\n*** Errors: 2\n\nline 3, col 8 to line 3, col 14 of module Main\n\nUnknown operator: `Missing'.\n\n\nline 3, col 6 to line 3, col 6 of module Main\n\nOperator name J is incomplete.\n\n\n"
    );
}

// SANY's corpus ProofsTest: `processTheorem` adds a theorem whose statement is an expression to the
// symbol table before its proof, which may name it as one.
#[test]
fn reads_a_theorem_named_as_an_expression_in_its_own_proof() {
    assert_eq!(
        get_text(
            "own-proof",
            "---- MODULE Main ----\nOp(x) == x\nTHEOREM T == TRUE\n<1> QED BY Op(T)\n====\n"
        ),
        "Parsing file Main File\nSemantic processing of module Main\nLinting of module Main\n"
    );
}

// E4351 and E4355: an ASSUME/PROVE, or a step that asserts no expression, used as an expression.
#[test]
fn reports_a_theorem_or_step_that_asserts_no_expression_named_as_one() {
    assert_eq!(
        get_text(
            "selected",
            "---- MODULE Main ----\nop(x) == x\nTHEOREM T == ASSUME TRUE PROVE TRUE\nA == T\nTHEOREM TRUE\n<1>a HAVE TRUE\n<1>b SUFFICES TRUE\n<1>c ASSUME TRUE PROVE TRUE\n<1>d CASE TRUE\n<1>e op(<1>a) /\\ op(<1>b) /\\ op(<1>c) /\\ op(<1>d)\n<1> QED\n====\n"
        ),
        "Parsing file Main File\nSemantic processing of module Main\nSemantic errors:\n\n*** Errors: 5\n\nline 4, col 6 to line 4, col 6 of module Main\n\nASSUME/PROVE used where an expression is required.\n\n\nline 10, col 9 to line 10, col 12 of module Main\n\nHAVE proof step selected instead of expression.\n\n\nline 10, col 21 to line 10, col 24 of module Main\n\nSUFFICES proof step selected instead of expression.\n\n\nline 10, col 33 to line 10, col 36 of module Main\n\nASSUME/PROVE used where an expression is required.\n\n\nline 10, col 45 to line 10, col 48 of module Main\n\nCASE proof step selected instead of expression.\n\n\n"
    );
    // Where an operator is required, SANY checks the expected arity first.
    assert_eq!(
        get_text(
            "selected-argument",
            "---- MODULE Main ----\nTHEOREM T == ASSUME TRUE PROVE TRUE\nOp(F(_)) == 0\nA == Op(T)\n====\n",
        ),
        "Parsing file Main File\nSemantic processing of module Main\nSemantic errors:\n\n*** Errors: 2\n\nline 4, col 9 to line 4, col 9 of module Main\n\nExpected arity 1 but found operator of arity 0.\n\n\nline 4, col 6 to line 4, col 10 of module Main\n\nArgument number 1 to operator 'Op' \nshould be a 1-parameter operator.\n\n\n"
    );
}

// E4293: a definition at a deeper LET of an operator or function a LET declares RECURSIVE, and at
// the end of each LET that leaves one undefined, every one of its level so far, each once.
#[test]
fn reports_operators_a_let_declares_recursive_and_leaves_undefined() {
    assert_eq!(
        get_text(
            "recursive",
            "---- MODULE Main ----\nA == LET RECURSIVE F(_)\n     IN 1\nB == LET RECURSIVE G\n         H == LET G == 2 IN 0\n     IN 0\nE == LET RECURSIVE K IN 3\nC == LET RECURSIVE R\n         D == LET R[x \\in {}] == 0 IN 0\n     IN 0\n====\n"
        ),
        "Parsing file Main File\nSemantic processing of module Main\n*** Warnings: 1\n\nline 5, col 19 to line 5, col 24 of module Main\n\nMultiple declarations or definitions for symbol G.  \nThis duplicates the one at line 4, col 20 to line 4, col 20 of module Main.\n\n\n\nSemantic errors:\n\n*** Errors: 6\n\nline 2, col 20 to line 2, col 23 of module Main\n\nSymbol F declared in RECURSIVE statement but not defined.\n\n\nline 5, col 19 to line 5, col 24 of module Main\n\nRecursive operator G defined at wrong LET/IN level.\n\n\nline 4, col 20 to line 4, col 20 of module Main\n\nSymbol G declared in RECURSIVE statement but not defined.\n\n\nline 7, col 20 to line 7, col 20 of module Main\n\nSymbol K declared in RECURSIVE statement but not defined.\n\n\nline 9, col 19 to line 9, col 34 of module Main\n\nRecursive function R defined at wrong LET/IN level.\n\n\nline 8, col 20 to line 8, col 20 of module Main\n\nSymbol R declared in RECURSIVE statement but not defined.\n\n\n"
    );
}

// E4200: an unknown name, a constant, a variable or a parameter as a DEF entry, and a USE, HIDE or
// BY that keeps nothing.
#[test]
fn reports_def_entries_that_name_no_defined_operator() {
    assert_eq!(
        get_text(
            "defs",
            "---- MODULE Main ----\nCONSTANT C\nVARIABLE v\nop == 1\nUSE DEF Missing\nUSE DEF C, v\nUSE DEF op, Nope\nTHEOREM TRUE\n<1>1 HIDE DEF C\n<1> QED BY DEF Gone\n====\n"
        ),
        "Parsing file Main File\nSemantic processing of module Main\nSemantic errors:\n\n*** Errors: 13\n\nline 5, col 9 to line 5, col 15 of module Main\n\nUnknown operator: `Missing'.\n\n\nline 5, col 9 to line 5, col 15 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 5, col 1 to line 5, col 15 of module Main\n\nEmpty USE or HIDE statement.\n\n\nline 6, col 9 to line 6, col 9 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 6, col 12 to line 6, col 12 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 6, col 1 to line 6, col 12 of module Main\n\nEmpty USE or HIDE statement.\n\n\nline 7, col 13 to line 7, col 16 of module Main\n\nUnknown operator: `Nope'.\n\n\nline 7, col 13 to line 7, col 16 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 9, col 15 to line 9, col 15 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 9, col 6 to line 9, col 15 of module Main\n\nEmpty USE or HIDE statement.\n\n\nline 10, col 16 to line 10, col 19 of module Main\n\nUnknown operator: `Gone'.\n\n\nline 10, col 16 to line 10, col 19 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 10, col 9 to line 10, col 19 of module Main\n\nEmpty BY\n\n\n"
    );
    // An operator symbol is kept where a module defines it, and otherwise not followed.
    assert_eq!(
        get_text(
            "defs-symbol",
            "---- MODULE Main ----\nEXTENDS Naturals\nUSE DEF +\n====\n"
        ),
        "Parsing file Main File\nParsing file Naturals Standard\nSemantic processing of module Naturals\nSemantic processing of module Main\nLinting of module Main\n"
    );
    // A DEFINE step and a selection of a definition are kept; another step, a selection of
    // nothing, and a module named in a fact or DEF clause are not followed.
    assert_eq!(
        get_text(
            "defs-kept",
            "---- MODULE Main ----\n---- MODULE Inner ----\nH == 0\n====\nV == INSTANCE Inner\nTHEOREM TRUE\n<1>1 DEFINE G == 2\n<1> QED BY DEF <1>1, V!H\n====\n"
        ),
        "Parsing file Main File\nSemantic processing of module Main\nLinting of module Main\n"
    );
    // `generateUseOrHide` keeps no step and no module SANY hasn't read, and `genIdToSelector`
    // takes no parenthesized name.
    for (name, source, errors) in [
        (
            "defs-step",
            "---- MODULE Main ----\nTHEOREM TRUE\n<1>1 TRUE\n<1> QED BY DEF <1>1\n====\n",
            "*** Errors: 2\n\nline 4, col 16 to line 4, col 19 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 4, col 9 to line 4, col 19 of module Main\n\nEmpty BY\n\n\n",
        ),
        (
            "defs-module",
            "---- MODULE Main ----\nUSE DEF Nope, MODULE Gone\n====\n",
            "*** Errors: 4\n\nline 2, col 9 to line 2, col 12 of module Main\n\nUnknown operator: `Nope'.\n\n\nline 2, col 9 to line 2, col 12 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 2, col 22 to line 2, col 25 of module Main\n\nModule `Gone' used without being extended or instantiated.\n\n\nline 2, col 1 to line 2, col 25 of module Main\n\nEmpty USE or HIDE statement.\n\n\n",
        ),
        (
            "defs-parenthesized",
            "---- MODULE Main ----\nUSE DEF (Missing)\n====\n",
            "*** Errors: 4\n\nline 2, col 10 to line 2, col 16 of module Main\n\nUnexpected token found.\n\n\nline 2, col 10 to line 2, col 16 of module Main\n\nNeed name or step number here, not `N_GeneralId'.\n\n\nline 2, col 9 to line 2, col 17 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 2, col 1 to line 2, col 17 of module Main\n\nEmpty USE or HIDE statement.\n\n\n",
        ),
        (
            "facts-module",
            "---- MODULE Main ----\nUSE MODULE Gone\n====\n",
            "*** Errors: 2\n\nline 2, col 12 to line 2, col 15 of module Main\n\nModule `Gone' used without being extended or instantiated.\n\n\nline 2, col 1 to line 2, col 15 of module Main\n\nEmpty USE or HIDE statement.\n\n\n",
        ),
    ] {
        assert_eq!(
            get_text(name, source),
            format!(
                "Parsing file Main File\nSemantic processing of module Main\nSemantic errors:\n\n{errors}"
            ),
            "{name}"
        );
    }
    // A selection of nothing in a module is unknown.
    assert_eq!(
        get_text(
            "defs-selection",
            "---- MODULE Main ----\n---- MODULE Inner ----\nH == 0\n====\nV == INSTANCE Inner\nUSE DEF V!Missing\n====\n",
        ),
        "Parsing file Main File\nSemantic processing of module Main\nSemantic errors:\n\n*** Errors: 3\n\nline 6, col 9 to line 6, col 17 of module Main\n\nUnknown operator: `V!Missing'.\n\n\nline 6, col 9 to line 6, col 17 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 6, col 1 to line 6, col 17 of module Main\n\nEmpty USE or HIDE statement.\n\n\n"
    );
    assert_eq!(
        get_text(
            "defs-unknown-symbol",
            "---- MODULE Main ----\nUSE DEF Missing, +\n====\n",
        ),
        "Parsing file Main File\nSemantic processing of module Main\nSemantic errors:\n\n*** Errors: 5\n\nline 2, col 9 to line 2, col 15 of module Main\n\nUnknown operator: `Missing'.\n\n\nline 2, col 9 to line 2, col 15 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 2, col 18 to line 2, col 18 of module Main\n\nUnknown operator: `+'.\n\n\nline 2, col 18 to line 2, col 18 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 2, col 1 to line 2, col 18 of module Main\n\nEmpty USE or HIDE statement.\n\n\n"
    );
}

// E4223: a nested module named like a module SANY has already read.
// SpecObj.resolveNamesBetweenSpecAndExtention: SANY binds the name an extender instantiates to
// the inner module of the same name of the file it extends, and reads no file for it. The front
// end binds it where every module of the spec has a name of its own.
#[test]
fn binds_a_name_to_an_inner_module_of_an_extended_file() {
    let holder = "---- MODULE Holder ----\n---- MODULE Held ----\nValue == 2\n====\n====\n";
    let source =
        "---- MODULE Main ----\nEXTENDS Mid\nJ == INSTANCE Held\nASSUME J!Value = 2\n====\n";
    let mid = "---- MODULE Mid ----\nEXTENDS Holder\n====\n";
    assert_eq!(
        get_report_with_files("inner", source, &[("Mid", mid), ("Holder", holder)])
            .expect("a text")
            .text,
        "Parsing file Main File\nParsing file Mid File\nParsing file Holder File\nSemantic processing of module Holder\nSemantic processing of module Mid\nSemantic processing of module Main\nLinting of module Holder\nLinting of module Mid\nLinting of module Main\n"
    );
}

// Where only an inner module of a file extends the file holding the inner module, SANY binds the
// names of that inner module alone, not those of the modules extending the file.
#[test]
fn binds_no_name_for_the_modules_extending_a_file_whose_inner_module_extends() {
    let files = [
        (
            "B",
            "---- MODULE B ----\n---- MODULE K ----\nEXTENDS Holder\n====\n====\n",
        ),
        (
            "Holder",
            "---- MODULE Holder ----\n---- MODULE Held ----\nQ == 2\n====\n====\n",
        ),
    ];
    let fatal = "In module I\n\nCannot find source file for module Held imported in module I.";
    assert_eq!(
        get_report_with_files(
            "inner-extender",
            "---- MODULE Main ----\n---- MODULE I ----\nEXTENDS B\nJ == INSTANCE Held\n====\n====\n",
            &files
        )
        .expect("a text")
        .text,
        format!(
            "Parsing file Main File\nParsing file B File\nParsing file Holder File\n\nFatal errors while parsing TLA+ spec in file Main\n\n{fatal}\n*** Errors: 1\n\n{fatal}\n\n\n\n"
        )
    );
}

#[test]
fn reports_a_nested_module_named_like_a_standard_module_it_extends() {
    assert_eq!(
        get_text(
            "module",
            "---- MODULE Main ----\nEXTENDS Naturals\n---- MODULE Naturals ----\n====\nINSTANCE Naturals\n====\n"
        ),
        "Parsing file Main File\nParsing file Naturals Standard\nSemantic processing of module Naturals\nSemantic processing of module Main\nSemantic errors:\n\n*** Errors: 1\n\nline 3, col 1 to line 4, col 4 of module Main\n\nMultiply-defined module 'Naturals': this definition or declaration conflicts \nwith the one at line 1, col 1 to line 36, col 77 of module Naturals.\n\n\n"
    );
}

// E4294_Module: a nested module ends the recursive section's count, so the definition after it
// makes SANY's generator throw (`endOpDefNode`), which `SANY.parse` prints after the module's
// "Semantic processing" line, with no messages. Without that definition nothing throws, as the
// grid's PUndefinedAfterModule records.
#[test]
fn ends_with_the_exception_sanys_generator_throws_for_a_module_in_a_recursive_section() {
    let report = get_report(
        "exception",
        "---- MODULE Main ----\nRECURSIVE op\n---- MODULE Inner ----\n====\nop == 0\n====\n",
    )
    .expect("a text");
    let exception = "util.WrongInvocationException: Defined more recursive operators than were declared in RECURSIVE statements.";
    assert!(report.is_failed);
    assert_eq!(report.exception.as_deref(), Some(exception));
    assert_eq!(
        report.text,
        format!("Parsing file Main File\nSemantic processing of module Main\n{exception}\n")
    );
}

// SANY's corpus AssumeProveTest: an assumption may be a labeled ASSUME/PROVE, which a proof names
// as a fact.
#[test]
fn reads_a_labeled_assume_prove_named_as_a_fact() {
    assert_eq!(
        get_text(
            "labeled-assume-prove",
            "---- MODULE Main ----\nTHEOREM T ==\n  ASSUME inner :: ASSUME NEW c PROVE c = c, TRUE\n  PROVE TRUE\nPROOF BY T, T!inner\n====\n",
        ),
        "Parsing file Main File\nSemantic processing of module Main\nLinting of module Main\n"
    );
    // Named past its label, or as an expression, SANY's generator reports it.
    for (proof, report) in [
        (
            "PROOF BY T!inner!1",
            "Parsing file Main File\nSemantic processing of module Main\nLinting of module Main\n",
        ),
        (
            "PROOF BY T!inner = T!inner",
            "Parsing file Main File\nSemantic processing of module Main\nSemantic errors:\n\n*** Errors: 2\n\nline 5, col 10 to line 5, col 16 of module Main\n\nASSUME/PROVE used where an expression is required.\n\n\nline 5, col 20 to line 5, col 26 of module Main\n\nASSUME/PROVE used where an expression is required.\n\n\n",
        ),
    ] {
        assert_eq!(
            get_text(
                "labeled-assume-prove-selected",
                &format!(
                    "---- MODULE Main ----\nTHEOREM T ==\n  ASSUME inner :: ASSUME NEW c PROVE c = c, TRUE\n  PROVE TRUE\n{proof}\n====\n"
                ),
            ),
            report,
            "{proof}"
        );
    }
}

// TLC's test-model UseHideModuleDefsXml and suite test208: `generateUseOrHide` takes a module that
// `SymbolTable.resolveModule` finds, the current module, an extended module or an inner module
// defined before, as a fact or a DEF entry.
#[test]
fn reads_a_module_named_as_a_fact_or_def_entry() {
    let text = get_text(
        "module-fact",
        "---- MODULE Main ----\nEXTENDS Naturals\n---- MODULE Inner ----\n====\nUSE MODULE Main, MODULE Inner DEF MODULE Naturals\nHIDE DEFS MODULE Inner\n====\n",
    );
    assert!(!text.contains("Semantic errors"), "{text}");
    assert!(text.ends_with("Linting of module Main\n"), "{text}");
    // A module defined later, or one SANY hasn't read, is unsupported.
    for (statement, range, name) in [
        ("USE MODULE Inner", (12, 16), "Inner"),
        ("USE DEF MODULE Sequences", (16, 24), "Sequences"),
    ] {
        assert_eq!(
            get_text(
                "module-fact-missing",
                &format!(
                    "---- MODULE Main ----\n{statement}\n---- MODULE Inner ----\n====\n====\n"
                ),
            ),
            format!(
                "Parsing file Main File\nSemantic processing of module Main\nSemantic errors:\n\n*** Errors: 2\n\nline 2, col {} to line 2, col {} of module Main\n\nModule `{name}' used without being extended or instantiated.\n\n\nline 2, col 1 to line 2, col {} of module Main\n\nEmpty USE or HIDE statement.\n\n\n",
                range.0, range.1, range.1
            ),
            "{statement}"
        );
    }
}

// A LET's recursive section starts at its RECURSIVE statement and ends with the definition of the
// last operator it declares (`Generator.processRecursive`, `setRecursionFields`), so only the
// definitions made in between take the section's level. SANY at TLC 1.7.4 and at d8fb231 accepts
// a constant definition before or after the section, and rejects one inside it, where it takes
// the temporal level of `R` and the assumption reads it.
#[test]
fn levels_only_the_definitions_of_a_lets_recursive_section() {
    let spec = |definitions: &str| {
        format!("---- MODULE Main ----\nP == LET {definitions}\n     IN A\nASSUME P\n====\n")
    };
    let accepted = "Parsing file Main File\nSemantic processing of module Main\n";
    for (name, definitions) in [
        (
            "before",
            "A == TRUE\n         RECURSIVE R\n         R == []TRUE",
        ),
        (
            "after",
            "RECURSIVE R\n         R == []TRUE\n         A == TRUE",
        ),
    ] {
        for version in [TlcVersion::Master, TlcVersion::V1_7_4] {
            let text = get_report_in(
                &format!("section-{name}-{version:?}"),
                &spec(definitions),
                version,
            )
            .expect("a text")
            .text;
            let expected = match version {
                TlcVersion::Master => format!("{accepted}Linting of module Main\n"),
                TlcVersion::V1_7_4 => accepted.to_owned(),
            };
            assert_eq!(text, expected, "{name} {version:?}");
        }
    }
    let inside = spec("RECURSIVE R\n         A == TRUE\n         R == []TRUE");
    let text = get_report_in("section-inside", &inside, TlcVersion::Master)
        .expect("a text")
        .text;
    assert!(
        text.contains(
            "Level error: assumptions must be level 0 (Constant), \nbut this one has level 3."
        ),
        "{text}"
    );
    assert!(matches!(
        get_report_in("section-inside-174", &inside, TlcVersion::V1_7_4),
        Err(FrontError::NotYet(_))
    ));
}

// SANY checks a section's recursive operators in the order its RECURSIVE statement declares them
// (`Generator.processRecursive`), whatever the order of their definitions: declared `R(_), S(_)`,
// R's check gives A its temporal level and `[](A(x' = x))` is a temporal formula, which SANY at
// TLC 1.7.4 accepts; declared `S(_), R(_)`, S's check reads A at constant level first, and
// SANY reports "[] followed by action not of form [A]_v.".
#[test]
fn checks_a_sections_recursive_operators_in_their_declared_order() {
    let spec = |declared: &str| {
        format!(
            "---- MODULE Main ----\nVARIABLE x\nSpec == LET RECURSIVE {declared}\n            A(n) == R(n)\n            Bad == [](A(x' = x))\n            S(n) == A(n)\n            R(n) == []n\n        IN Bad\n====\n"
        )
    };
    let accepted = "Parsing file Main File\nSemantic processing of module Main\n";
    for version in [TlcVersion::Master, TlcVersion::V1_7_4] {
        let text = get_report_in(
            &format!("declared-{version:?}"),
            &spec("R(_), S(_)"),
            version,
        )
        .expect("a text")
        .text;
        let expected = match version {
            TlcVersion::Master => format!("{accepted}Linting of module Main\n"),
            TlcVersion::V1_7_4 => accepted.to_owned(),
        };
        assert_eq!(text, expected, "{version:?}");
    }
    let reversed = spec("S(_), R(_)");
    let text = get_report_in("declared-reversed", &reversed, TlcVersion::Master)
        .expect("a text")
        .text;
    assert!(
        text.contains("[] followed by action not of form [A]_v."),
        "{text}"
    );
    assert!(matches!(
        get_report_in("declared-reversed-174", &reversed, TlcVersion::V1_7_4),
        Err(FrontError::NotYet(_))
    ));
}

/// SANY's report with the Java frames of tlc2.TLC below `SANY.parse`, which its stack traces end
/// with.
fn get_tlc_report(name: &str, source: &str) -> Result<SanyText, FrontError> {
    get_report_called(name, source, &[], TlcVersion::Master, Some(TLC_CALLERS))
}

const TLC_CALLERS: &[&str] = &[
    "tlc2.tool.impl.SpecProcessor.processSpec(SpecProcessor.java:431)",
    "tlc2.tool.impl.SpecProcessor.<init>(SpecProcessor.java:201)",
    "tlc2.tool.impl.Spec.<init>(Spec.java:111)",
    "tlc2.tool.impl.Tool.<init>(Tool.java:212)",
    "tlc2.tool.impl.Tool.<init>(Tool.java:202)",
    "tlc2.tool.impl.Tool.<init>(Tool.java:187)",
    "tlc2.tool.impl.FastTool.<init>(FastTool.java:62)",
    "tlc2.TLC.process(TLC.java:1400)",
    "tlc2.TLC.main(TLC.java:364)",
];

fn get_tlc_frames() -> String {
    TLC_CALLERS
        .iter()
        .map(|frame| format!("\tat {frame}\n"))
        .collect()
}

// TLC at d8fb231 prints these: genIdToSelector reads the IdPrefix of a DEF clause entry with
// arguments after it as one IdPrefixElement, and throws where it has other than two or three.
#[test]
fn prints_the_stack_trace_of_an_abort_on_a_def_entry_with_arguments_after_a_prefix() {
    let cases = [
        (
            "abort-steps",
            "---- MODULE Main ----\n---- MODULE Inner ----\nB(x) == 2\n====\nI(y) == INSTANCE Inner\nTHEOREM TRUE BY DEF B(1), Z\nTHEOREM TRUE\n<1>1. TRUE\n  <2>1. TRUE BY DEF I(1)!B(1)\n  <2> QED OBVIOUS\n<1> QED OBVIOUS\n====\n",
            "Parsing file Main File\nSemantic processing of module Main\nFatal errors in semantic processing of TLA spec Main\nnull\nStack trace for exception:\n\nline 9, col 21 to line 9, col 25 of module Main\n\nInternal error: IdPrefixElement has other than 2 or 3 heirs.\n\tat tla2sany.semantic.Errors.addMessage(Errors.java:166)\n\tat tla2sany.semantic.Generator.genIdToSelector(Generator.java:557)\n\tat tla2sany.semantic.Generator.generateUseOrHide(Generator.java:6680)\n\tat tla2sany.semantic.Generator.generateLeafProof(Generator.java:6509)\n\tat tla2sany.semantic.Generator.generateProof(Generator.java:5787)\n\tat tla2sany.semantic.Generator.generateProof(Generator.java:6399)\n\tat tla2sany.semantic.Generator.generateProof(Generator.java:6399)\n\tat tla2sany.semantic.Generator.processTheorem(Generator.java:5719)\n\tat tla2sany.semantic.Generator.generateModule(Generator.java:2277)\n\tat tla2sany.semantic.Generator.generate(Generator.java:2166)\n\tat tla2sany.drivers.SANY.frontEndSemanticAnalysis(SANY.java:452)\n\tat tla2sany.drivers.SANY.parse(SANY.java:196)\n{TLC_FRAMES}Semantic errors detected before the unexpected exception:\n\n*** Errors: 7\n\nline 6, col 21 to line 6, col 24 of module Main\n\nWas expecting a GeneralId.\n\n\nline 6, col 22 to line 6, col 24 of module Main\n\nSelector `!(...)' should not have argument(s).\n\n\nline 6, col 21 to line 6, col 24 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 6, col 27 to line 6, col 27 of module Main\n\nUnknown operator: `Z'.\n\n\nline 6, col 27 to line 6, col 27 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 6, col 14 to line 6, col 27 of module Main\n\nEmpty BY\n\n\nline 9, col 21 to line 9, col 25 of module Main\n\nInternal error: IdPrefixElement has other than 2 or 3 heirs.\n\n\n\n",
        ),
        (
            "abort-inner",
            "---- MODULE Main ----\n---- MODULE Outer ----\n---- MODULE Inner ----\nB(x) == 2\n====\nI == INSTANCE Inner\nTHEOREM TRUE\n<1> USE DEF I!B!C!D!E(1)\n<1> QED OBVIOUS\n====\n====\n",
            "Parsing file Main File\nSemantic processing of module Main\nFatal errors in semantic processing of TLA spec Main\nnull\nStack trace for exception:\n\nline 8, col 13 to line 8, col 20 of module Main\n\nInternal error: IdPrefixElement has other than 2 or 3 heirs.\n\tat tla2sany.semantic.Errors.addMessage(Errors.java:166)\n\tat tla2sany.semantic.Generator.genIdToSelector(Generator.java:557)\n\tat tla2sany.semantic.Generator.generateUseOrHide(Generator.java:6680)\n\tat tla2sany.semantic.Generator.generateProof(Generator.java:6014)\n\tat tla2sany.semantic.Generator.processTheorem(Generator.java:5719)\n\tat tla2sany.semantic.Generator.generateModule(Generator.java:2277)\n\tat tla2sany.semantic.Generator.generateModule(Generator.java:2246)\n\tat tla2sany.semantic.Generator.generate(Generator.java:2166)\n\tat tla2sany.drivers.SANY.frontEndSemanticAnalysis(SANY.java:452)\n\tat tla2sany.drivers.SANY.parse(SANY.java:196)\n{TLC_FRAMES}Semantic errors detected before the unexpected exception:\n\n*** Errors: 1\n\nline 8, col 13 to line 8, col 20 of module Main\n\nInternal error: IdPrefixElement has other than 2 or 3 heirs.\n\n\n\n",
        ),
        (
            "abort-hide",
            "---- MODULE Main ----\nA == lab :: 1\nHIDE DEF A!lab(1)\n====\n",
            "Parsing file Main File\nSemantic processing of module Main\nFatal errors in semantic processing of TLA spec Main\nnull\nStack trace for exception:\n\nline 3, col 10 to line 3, col 11 of module Main\n\nInternal error: IdPrefixElement has other than 2 or 3 heirs.\n\tat tla2sany.semantic.Errors.addMessage(Errors.java:166)\n\tat tla2sany.semantic.Generator.genIdToSelector(Generator.java:557)\n\tat tla2sany.semantic.Generator.generateUseOrHide(Generator.java:6680)\n\tat tla2sany.semantic.Generator.generateModule(Generator.java:2287)\n\tat tla2sany.semantic.Generator.generate(Generator.java:2166)\n\tat tla2sany.drivers.SANY.frontEndSemanticAnalysis(SANY.java:452)\n\tat tla2sany.drivers.SANY.parse(SANY.java:196)\n{TLC_FRAMES}Semantic errors detected before the unexpected exception:\n\n*** Errors: 1\n\nline 3, col 10 to line 3, col 11 of module Main\n\nInternal error: IdPrefixElement has other than 2 or 3 heirs.\n\n\n\n",
        ),
    ];
    for (name, source, expected) in cases {
        let report = get_tlc_report(name, source).expect("a text");
        assert_eq!(
            report.text,
            expected.replace("{TLC_FRAMES}", &get_tlc_frames()),
            "{name}"
        );
        assert!(report.is_failed && report.is_aborted, "{name}");
        assert!(
            report.exception.is_none() && report.report.is_none(),
            "{name}"
        );
    }
}

#[test]
fn declines_an_abort_for_a_program_whose_java_frames_are_unknown() {
    let source = "---- MODULE Main ----\nA == lab :: 1\nHIDE DEF A!lab(1)\n====\n";
    assert!(matches!(
        get_report("unknown-frames", source),
        Err(FrontError::NotYet(reason)) if reason.contains("Java frames")
    ));
}

// Two or three IdPrefixElements genIdToSelector reads as selectors, the second as the first's
// arguments; an IdPrefixElement with arguments before a name without them is a GeneralId.
#[test]
fn reports_a_def_entry_with_arguments_after_two_or_three_prefix_elements() {
    let report = get_tlc_report(
        "prefix-elements",
        "---- MODULE Main ----\n---- MODULE Inner ----\nB(x) == 2\n====\nI(y) == INSTANCE Inner\nTHEOREM TRUE BY DEF I(1)!B!C(1), I!B!C!D(1), I(1)!B\n====\n",
    )
    .expect("a text");
    assert_eq!(
        report.text,
        "Parsing file Main File\nSemantic processing of module Main\nSemantic errors:\n\n*** Errors: 11\n\nline 6, col 21 to line 6, col 31 of module Main\n\nWas expecting a GeneralId.\n\n\nline 6, col 21 to line 6, col 25 of module Main\n\nUnexpected token found.\n\n\nline 6, col 21 to line 6, col 25 of module Main\n\nNeed name or step number here, not `N_IdPrefixElement'.\n\n\nline 6, col 21 to line 6, col 31 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 6, col 34 to line 6, col 43 of module Main\n\nWas expecting a GeneralId.\n\n\nline 6, col 34 to line 6, col 35 of module Main\n\nUnexpected token found.\n\n\nline 6, col 34 to line 6, col 35 of module Main\n\nSelector `N_IdPrefixElement' should not have argument(s).\n\n\nline 6, col 34 to line 6, col 43 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 6, col 46 to line 6, col 46 of module Main\n\nSelector `I' should not have argument(s).\n\n\nline 6, col 46 to line 6, col 51 of module Main\n\nDEF clause entry should describe a defined operator.\n\n\nline 6, col 14 to line 6, col 51 of module Main\n\nEmpty BY\n\n\n"
    );
    assert!(report.is_failed && !report.is_aborted);
}

// SANY names a prefix operator parameter written `~ _` by its image, which the front end doesn't
// follow.
#[test]
fn declines_a_prefix_operator_parameter() {
    let report = get_report(
        "prefix-parameter",
        "---- MODULE Main ----\nop(~ _) == 1\n====\n",
    );
    assert!(matches!(report, Err(FrontError::NotYet(_))));
}

#[test]
fn lists_the_constants_the_root_module_declares_and_extends() {
    let files = [
        ("A", "---- MODULE A ----\nEXTENDS B\nCONSTANT a\n===="),
        ("B", "---- MODULE B ----\nCONSTANT b(_)\n===="),
        ("C", "---- MODULE C ----\nCONSTANT c\n===="),
        (
            "D",
            "---- MODULE D ----\n---- MODULE Inner ----\nCONSTANT d\n====\n====",
        ),
    ];
    let list = |body: &str| {
        let source = format!("---- MODULE Main ----\n{body}\n====");
        let report = get_report_with_files("declared-constants", &source, &files);
        let mut names = report.expect("a text").declared_constants?;
        names.sort();
        Some(names.join(" "))
    };
    assert_eq!(
        list("EXTENDS A\nCONSTANT m\nI == INSTANCE C WITH c <- 1").as_deref(),
        Some("a b m")
    );
    assert_eq!(list("EXTENDS Naturals").as_deref(), Some(""));
    assert_eq!(list("EXTENDS D"), None);
    assert_eq!(list("x == 1 +"), None);
}
