//! The configuration parser on cases TLC's `ModelConfig.parse` decides in its own way.
//! `scripts/front-differential.ts config` holds it to `src/config.ts` on every corpus `.cfg`.

use tla_front::TlcVersion;
use tla_front::config::{ConfigValue, parse_config};

fn error(source: &str, version: TlcVersion) -> String {
    parse_config(source, version).expect_err("an error").message
}

#[test]
fn reads_constants_substitutions_and_lists() {
    let config = parse_config(
        "CONSTANTS N = 3 P <- Q S = {a, \"b\", TRUE} F(1) = [M] x\nINIT Init NEXT Next\nINVARIANTS A B\nCHECK_DEADLOCK FALSE",
        TlcVersion::Master,
    )
    .expect("a config");
    assert_eq!(config.constants.len(), 3);
    assert_eq!(config.constants[0].value, ConfigValue::Number(3.0));
    assert_eq!(config.substitutions[0].target, "Q");
    assert_eq!(config.constants[2].module.as_deref(), Some("M"));
    assert_eq!(config.invariants, ["A", "B"]);
    assert!(!config.check_deadlock);
}

#[test]
fn preserves_string_token_images_in_substitutions() {
    let config = parse_config(
        r#"CONSTANTS A <- "Foo" B <- [M] "a\"b" C = "Foo""#,
        TlcVersion::Master,
    )
    .expect("a config");
    assert_eq!(config.substitutions[0].target, "\"Foo\"");
    assert_eq!(config.substitutions[1].target, "\"a\\\"b\"");
    assert_eq!(config.constants[0].value, ConfigValue::String("Foo".into()));
}

#[test]
fn preserves_string_images_in_names_without_treating_them_as_keywords() {
    let config = parse_config(
        r#"INIT "Init" NEXT Next INVARIANTS "INIT" "" "a\"b" CONSTANT "N" = 1"#,
        TlcVersion::Master,
    )
    .expect("a config");
    assert_eq!(config.init.as_deref(), Some("\"Init\""));
    assert_eq!(config.next.as_deref(), Some("Next"));
    assert_eq!(config.invariants, ["\"INIT\"", "\"\"", "\"a\\\"b\""]);
    assert_eq!(config.constants[0].name, "\"N\"");
}

#[test]
fn reports_errors_as_tlc_does() {
    assert_eq!(
        error("INIT Init\nINIT Other", TlcVersion::Master),
        "TLC found an error in the configuration file at line 2\nThe keyword INIT appeared twice."
    );
    assert_eq!(
        error("ALIAS A", TlcVersion::V1_7_4),
        "TLC found an error in the configuration file at line 1\nIt was expecting a keyword, but did not find it."
    );
    assert_eq!(
        error("CONSTANT N = \"open", TlcVersion::Master),
        "TLC found an error in the configuration file:\nLexical error at line 2, column 0.  Encountered: <EOF> after : \"\\\"open\\n\""
    );
    assert_eq!(
        error("INIT\n  \u{1F600}", TlcVersion::Master),
        "TLC found an error in the configuration file:\nLexical error at line 2, column 3.  Encountered: \"\\ud83d\" (55357), after : \"\""
    );
    assert_eq!(
        error("\\* ignored\r\tCONSTANT K = \"😀\\b\"", TlcVersion::Master),
        r#"TLC found an error in the configuration file:
Lexical error at line 2, column 26.  Encountered: "b" (98), after : "\"\ud83d\ude00\\""#
    );
    let legacy = parse_config(r#"CONSTANT K = "\b""#, TlcVersion::V1_7_4).unwrap_err();
    assert_eq!(
        legacy.unworded,
        Some("a backslash in a configuration's string before no escape sequence")
    );
}

#[test]
fn preserves_the_npm_configuration_dialect() {
    use tla_front::config::parse_library_config;

    let source =
        r#"INIT "Init" INVARIANTS [] "Next" CONSTANTS A <- "Target" N = 4294967296 S = "a\"b" "#;
    let model = parse_library_config(source).unwrap();
    assert_eq!(model.init.as_deref(), Some("Init"));
    assert_eq!(model.invariants, ["[", "]", "Next"]);
    assert_eq!(model.substitutions[0].target, "Target");
    assert_eq!(model.constants[0].value, ConfigValue::Number(4294967296.0));
    assert_eq!(
        model.constants[1].value,
        ConfigValue::String(r#"a\"b"#.into())
    );
    assert_eq!(
        parse_library_config(r#"CONSTANT K = "\b""#)
            .unwrap()
            .constants[0]
            .value,
        ConfigValue::String(r#"\b"#.into())
    );
    assert!(parse_library_config("(* outer (* inner *) *) INIT Init").is_err());
    assert!(parse_config("(* outer (* inner *) *) INIT Init", TlcVersion::Master).is_ok());
}
