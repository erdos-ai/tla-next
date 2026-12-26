use tla_front::TlcVersion;
use tla_front::parser::parse_sany_module;
use tla_front::sany_parse_error::{get_sany_174_lexical_error, get_sany_parse_error};

fn parse_error(source: &str) -> Option<String> {
    get_sany_parse_error(source, TlcVersion::Master)
}

#[test]
fn accepts_a_module_that_parses() {
    assert_eq!(
        parse_error("---- MODULE M ----\nx == a + b * c\n===="),
        None
    );
    assert_eq!(
        parse_error("---- MODULE M ----\nx == /\\ a\n  /\\ b\n===="),
        None
    );
}

#[test]
fn reports_where_the_parser_fails_and_its_productions() {
    assert_eq!(
        parse_error("---- MODULE M ----\nx == 1 +\n====").as_deref(),
        Some(
            "***Parse Error***\nEncountered \"====\" at line 3, column 1 and token \"+\" \n\nResidual stack trace follows:\nExtendableExpr starting at line 3, column 1.\nExtendableExpr starting at line 2, column 6.\nExpression starting at line 2, column 6.\nDefinition starting at line 2, column 1.\nModule body starting at line 2, column 1.\n"
        )
    );
}

#[test]
fn reports_lexical_errors() {
    assert_eq!(
        parse_error("---- MODULE M ----\nx == \"a\\q\"\n====").as_deref(),
        Some("Lexical error at line 2, column 9.  Encountered: \"q\" (113), after : \"\\\"a\\\\\"")
    );
    let source = "---- MODULE M ----\nx == \"é∀ŝ\"\ny == ŝ\n====";
    assert_eq!(
        parse_error(source).as_deref(),
        Some("Lexical error at line 3, column 6.  Encountered: \"\\u015d\" (349), after : \"\"")
    );
    assert_eq!(
        get_sany_174_lexical_error(source).as_deref(),
        Some(
            "Lexical error at line 2, column 8.  Encountered: \"\\u2200\" (8704), after : \"\\\"\\u00e9\""
        )
    );
}

#[test]
fn reports_except_at_fields_as_parser_errors_without_a_parse_exception() {
    assert_eq!(
        parse_error("---- MODULE M ----\nx == [[a |-> 1] EXCEPT !.@ = 2]\n===="),
        Some("@ used in !.@".to_owned())
    );
    assert_eq!(
        parse_error("---- MODULE M ----\nx == [[a |-> 1] EXCEPT !.@ = 2, !.@ = 3]\n===="),
        Some("@ used in !.@\n@ used in !.@".to_owned())
    );
}

#[test]
fn preserves_parser_error_order_when_java_lookahead_reaches_a_lexical_error() {
    let error =
        parse_error("---- MODULE M ----\nbad == [[a |-> 1] EXCEPT !.@ = \"unclosed\n====\n")
            .expect("a lexical error");
    assert!(error.starts_with("Lexical error"));
    let error = parse_error(
        "---- MODULE M ----\nbad == [[a |-> 1] EXCEPT !.@ = 2]\nLater == 2 (* unclosed\n====\n",
    )
    .expect("parser and lexical errors");
    assert!(error.starts_with("@ used in !.@\nLexical {error: EOF reached"));
}

#[test]
fn reports_where_a_record_constructor_has_an_expression_for_a_field_name() {
    let source = concat!(
        "---- MODULE definition_parse_error ----\n",
        "EXTENDS Integers\n",
        "CONSTANT Limit\n",
        "VARIABLE x\n",
        "Bad == [a/b |-> 1]\n",
        "Derived == Bad.a\n",
        "Init == x = 0\n",
        "Next == x < Limit /\\ x' = x + 1\n",
        "Small == x <= Limit\n",
        "====\n",
    );
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Encountered \"|->\" at line 5, column 13 and token \"b\" \n",
            "\n",
            "Residual stack trace follows:\n",
            "Some [] Form starting at line 5, column 8.\n",
            "ExtendableExpr starting at line 5, column 8.\n",
            "Expression starting at line 5, column 8.\n",
            "Definition starting at line 5, column 1.\n",
            "Module body starting at line 3, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_lambda_outside_an_operator_argument_with_what_the_parser_expected() {
    let source = concat!(
        "---- MODULE lambda ----\n",
        "EXTENDS Naturals\n",
        "\n",
        "VARIABLES x\n",
        "\n",
        "Init == x = 0\n",
        "\n",
        "double == LAMBDA n : n * 2\n",
        "\n",
        "Next == x' = double[x] /\\ x < 5\n",
        "\n",
        "Inv == x <= 10 /\\ x >= 0\n",
        "\n",
        "====\n",
    );
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Was expecting \"Expression or Instance\"\n",
            "Encountered \"LAMBDA\" at line 8, column 11 and token \"==\" \n",
            "\n",
            "Residual stack trace follows:\n",
            "Definition starting at line 8, column 1.\n",
            "Module body starting at line 4, column 1.\n",
            "Module definition starting at line 1, column 1.\n",
        ))
    );
}

#[test]
fn reports_an_unbounded_declaration_in_a_function_constructor() {
    let source = concat!(
        "-------------------- MODULE FunctionConstructorOnlyBoundeds --------------------\n",
        "(* Test that function constructors allow only bounded declarations. *)\n",
        "f == [x \\in TRUE, y |-> TRUE]\n",
        "================================================================================\n",
    );
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Encountered \"|->\" at line 3, column 21 and token \"y\" \n",
            "\n",
            "Residual stack trace follows:\n",
            "Quant Bound starting at line 3, column 19.\n",
            "Some [] Form starting at line 3, column 6.\n",
            "ExtendableExpr starting at line 3, column 6.\n",
            "Expression starting at line 3, column 6.\n",
            "Definition starting at line 3, column 1.\n",
        ))
    );
}

#[test]
fn reports_an_operator_as_a_by_def_item_in_the_productions_of_a_proof() {
    let source = concat!(
        "--------------- MODULE Operators_test -------------\n",
        "z - y == z\n",
        "z + y == z\n",
        "THEOREM (z - y) = z\n",
        "BY DEF - , +\n",
        "=============================================================================\n",
    );
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Encountered \",\" at line 5, column 10 and token \"-\" \n",
            "\n",
            "Residual stack trace follows:\n",
            "ExtendableExpr starting at line 5, column 10.\n",
            "Expression starting at line 5, column 8.\n",
            "UseOrHideOrBy starting at line 5, column 1.\n",
            "Proof starting at line 5, column 1.\n",
            "Theorem starting at line 4, column 1.\n",
        ))
    );
}

#[test]
fn shows_the_tokens_a_failed_two_token_lookahead_read() {
    let source = "---- MODULE Github1417Local ----\nLOCAL hidden hidden == 42\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Was expecting \"LOCAL, INSTANCE, PROOF, ASSUMPTION, THEOREM, RECURSIVE, declaration, or definition\"\n",
            "Encountered \"LOCAL hidden\" at line 2, column 1 and token \"----\" \n",
            "\n",
            "Residual stack trace follows:\n",
            "Module body starting at line 2, column 1.\n",
            "Module definition starting at line 1, column 1.\n",
        ))
    );
}

#[test]
fn skips_text_before_the_module_header() {
    let source = concat!(
        "CAUSES the translator to throw an exception\n",
        "\n",
        "last modified on Sun 11 Dec 2005 at  0:30:16 UT by lamport\n",
        "\n",
        "---------------------------- MODULE bug-05-12-10 ----------------------------\n",
        "EXTENDS Naturals, Sequences, FiniteSets , TLC\n",
    );
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Was expecting \"----\"\n",
            "Encountered \"-\" at line 5, column 40 and token \"bug\" \n",
            "\n",
            "Residual stack trace follows:\n",
            "Begin module starting at line 5, column 1.\n",
            "Module definition starting at line 5, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_file_without_a_module_header_at_its_last_character() {
    let source = "CAUSES the translator to throw an exception\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Was expecting \"---- MODULE (beginning of module)\"\n",
            "Encountered \"<EOF>\" at line 1, column 44 and token \"\" \n",
            "\n",
            "Residual stack trace follows:\n",
            "Begin module starting at line 1, column 44.\n",
            "Module definition starting at line 1, column 44.\n",
        ))
    );
}

#[test]
fn reports_a_precedence_conflict() {
    let source = "---- MODULE Test ----\nF == a = b = c\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "\n",
            "  Precedence conflict between ops = in block line 2, col 8 to line 2, col 8 of module Test and =.\n",
            "\n",
            "Residual stack trace follows:\n",
            "ExtendableExpr starting at line 2, column 10.\n",
            "ExtendableExpr starting at line 2, column 6.\n",
            "Expression starting at line 2, column 6.\n",
            "Definition starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_precedence_conflict_with_a_prefix_minus() {
    let source = "---- MODULE Test ----\nF == x ^ -y\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "\n",
            "  Precedence conflict between ops ^ in block line 2, col 8 to line 2, col 8 of module Test and -..\n",
            "\n",
            "Residual stack trace follows:\n",
            "ExtendableExpr starting at line 2, column 6.\n",
            "Expression starting at line 2, column 6.\n",
            "Definition starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
            "Module definition starting at line 1, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_precedence_conflict_of_subset_with_cup() {
    let source = "---- MODULE Test ----\nF == SUBSET a \\cup b\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "\n",
            "  Precedence conflict between ops SUBSET in block line 2, col 6 to line 2, col 11 of module Test and \\union.\n",
            "\n",
            "Residual stack trace follows:\n",
            "ExtendableExpr starting at line 2, column 13.\n",
            "Expression starting at line 2, column 6.\n",
            "Definition starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
            "Module definition starting at line 1, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_precedence_conflict_of_domain_with() {
    let source = "---- MODULE Test ----\nF == DOMAIN a .. b\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "\n",
            "  Precedence conflict between ops DOMAIN in block line 2, col 6 to line 2, col 11 of module Test and ...\n",
            "\n",
            "Residual stack trace follows:\n",
            "ExtendableExpr starting at line 2, column 13.\n",
            "Expression starting at line 2, column 6.\n",
            "Definition starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
            "Module definition starting at line 1, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_precedence_conflict_with_a_postfix_operator() {
    let source = "---- MODULE Test ----\nF == ENABLED x'\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Precedence conflict between ops ENABLED in block line 2, col 15 to line 2, col 15 of module Test and '.\n",
            "\n",
            "Residual stack trace follows:\n",
            "ExtendableExpr starting at line 2, column 14.\n",
            "Expression starting at line 2, column 6.\n",
            "Definition starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
            "Module definition starting at line 1, column 1.\n",
        ))
    );
}

#[test]
fn reports_expressions_without_an_operator_between_them() {
    let source = "---- MODULE Test ----\nF == f[x \\in S |-> 1]\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Expression at location line 2, col 6 to line 2, col 6 of module Test and expression at location line 2, col 7 to line 2, col 21 of module Test follow each other without any intervening operator.\n",
            "\n",
            "Residual stack trace follows:\n",
            "Definition starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
            "Module definition starting at line 1, column 1.\n",
        ))
    );
}

#[test]
fn reports_an_expression_after_a_postfix_operator() {
    let source = "---- MODULE Test ----\nF == a' [b -> c]\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "\n",
            " Error following expression at  line 2, col 7 to line 2, col 7 of module Test, missing operator or separator.\n",
            "\n",
            "Residual stack trace follows:\n",
            "Definition starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
            "Module definition starting at line 1, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_that_may_be_a_mistyped() {
    let source = "---- MODULE Test ----\nF == a'\n  [b -> c] = 1\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "\n",
            "  *** Hint *** You may have mistyped ==\n",
            "  Illegal combination of operators ' in block line 2, col 7 to line 2, col 7 of module Test and =.\n",
            "\n",
            "Residual stack trace follows:\n",
            "ExtendableExpr starting at line 2, column 6.\n",
            "Expression starting at line 2, column 6.\n",
            "Definition starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
            "Module definition starting at line 1, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_junction_item_that_is_not_indented() {
    let source = "---- MODULE Test ----\nF == /\\ x = [a |-> 1,\nb |-> 2]\n     /\\ y\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Item at line 3, col 1 to line 3, col 7 of module Test is not properly indented inside conjunction or  disjunction list item at line 2, col 6 to line 3, col 8 of module Test\n",
            "\n",
            "Residual stack trace follows:\n",
            "AND-OR Junction starting at line 2, column 6.\n",
            "ExtendableExpr starting at line 2, column 6.\n",
            "Expression starting at line 2, column 6.\n",
            "Definition starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_after_something_other_than_a_label() {
    let source = "---- MODULE Test ----\nF == x' :: y\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "`::' at line 2, col 9 to line 2, col 10 of module Test does not follow a label.\n",
            "\n",
            "Residual stack trace follows:\n",
            "ExtendableExpr starting at line 2, column 6.\n",
            "Expression starting at line 2, column 6.\n",
            "Definition starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
            "Module definition starting at line 1, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_label_whose_removal_would_change_the_parse() {
    let source = "---- MODULE Test ----\nF == a * l(u, v) :: b + c\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Removing label at line 2, col 10 to line 2, col 16 of module Test would change expression parsing.\n",
            "\n",
            "Residual stack trace follows:\n",
            "ExtendableExpr starting at line 2, column 10.\n",
            "ExtendableExpr starting at line 2, column 6.\n",
            "Expression starting at line 2, column 6.\n",
            "Definition starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_declared_operator_with_a_domain() {
    let source = "---- MODULE Test ----\nTHEOREM ASSUME NEW F(_, _) \\in S PROVE TRUE\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "declared symbol with arguments before \\in at line 2, col 20 to line 2, col 26 of module Test\n",
            "\n",
            "Residual stack trace follows:\n",
            "NEW symbol declaration starting at line 2, column 16.\n",
            "Assume-Prove starting at line 2, column 9.\n",
            "Theorem starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
            "Module definition starting at line 1, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_proof_of_a_step_that_takes_none() {
    let source =
        "---- MODULE Test ----\nTHEOREM TRUE\n<1>1. HAVE TRUE\n  OBVIOUS\n<1>2. QED\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "line 3, col 7 to line 3, col 15 of module Test: proof of step that does not take a proof.\n",
            "\n",
            "Residual stack trace follows:\n",
            "Step starting at line 3, column 1.\n",
            "Proof starting at line 3, column 1.\n",
            "Theorem starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
            "Module definition starting at line 1, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_decimal_number_as_a_structural_term() {
    let source = "---- MODULE Test ----\nF == y!1.5\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Illegal structural term at line 2, col 8 to line 2, col 10 of module Test\n",
            "\n",
            "Residual stack trace follows:\n",
            "Bang Extension starting at line 2, column 7.\n",
            "Primitive expression starting at line 2, column 6.\n",
            "ExtendableExpr starting at line 2, column 6.\n",
            "Expression starting at line 2, column 6.\n",
            "Definition starting at line 2, column 1.\n",
        ))
    );
}

#[test]
fn reports_a_set_of_all_whose_expression_is_a_membership() {
    let source = "---- MODULE Test ----\nS == {1 \\in x : x \\in T}\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Form {a \\in b : c \\in d }, at line 2, is not allowed\n",
            "\n",
            "Residual stack trace follows:\n",
            "Some { } form starting at line 2, column 6.\n",
            "ExtendableExpr starting at line 2, column 6.\n",
            "Expression starting at line 2, column 6.\n",
            "Definition starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
        ))
    );
}

#[test]
fn reports_the_lexical_error_of_a_character_no_token_starts_with() {
    let source = "---- MODULE M ----\nx == 1 ; 2\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some("Lexical error at line 2, column 8.  Encountered: \";\" (59), after : \"\"")
    );
}

#[test]
fn reports_the_lexical_error_of_a_token_prefix() {
    let source = "---- MODULE M ----\nx == \"a\" ?\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some("Lexical error at line 2, column 11.  Encountered: \"\\n\" (10), after : \"?\"")
    );
}

#[test]
fn reports_the_lexical_error_of_an_invalid_escape() {
    let source = "---- MODULE M ----\nx == \"a\\qb\"\n====\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some("Lexical error at line 2, column 9.  Encountered: \"q\" (113), after : \"\\\"a\\\\\"")
    );
}

#[test]
fn reports_the_lexical_error_of_a_string_at_the_end_of_the_file() {
    let source = "---- MODULE M ----\nx == \"abc";
    assert_eq!(
        parse_error(source).as_deref(),
        Some("Lexical error at line 2, column 10.  Encountered: <EOF> after : \"\\\"abc\"")
    );
}

#[test]
fn reports_the_lexical_error_of_a_comment_that_ends_the_last_line() {
    let source = "---- MODULE M ----\n(* abc\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some("Lexical error at line 3, column 0.  Encountered: <EOF> after : \"\"")
    );
}

#[test]
fn reports_the_lexical_error_of_an_end_of_line_comment_at_the_end_of_the_file() {
    let source = "---- MODULE M ----\nx == 1 \\* abc";
    assert_eq!(
        parse_error(source).as_deref(),
        Some("Lexical error at line 2, column 14.  Encountered: <EOF> after : \"\"")
    );
}

#[test]
fn reports_the_lexical_error_of_a_comment_open_over_lines() {
    let source = "---- MODULE M ----\n(* abc\n\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some("Lexical {error: EOF reached, possibly open comment starting around line 2")
    );
}

#[test]
fn reports_the_lexical_error_of_a_comment_open_after_a_nested_comment() {
    let source = "---- MODULE M ----\n(* \n(* \n *) abc\n\n";
    assert_eq!(
        parse_error(source).as_deref(),
        Some("Lexical {error: EOF reached, possibly open comment starting around line 4")
    );
}

#[test]
fn reports_a_parse_error_for_a_comment_that_ends_the_file_with_a_bracket() {
    let source = "---- MODULE M ----\nx == 1\n(* abc (* d *)";
    assert!(
        parse_error(source)
            .unwrap()
            .starts_with("***Parse Error***\n")
    );
}

#[test]
fn reports_the_parse_error_before_a_lexical_error_in_a_token_the_parser_never_reads() {
    let source = "---- MODULE M ----\nOp == LET a == 1\n====\n\\* abc";
    assert_eq!(
        parse_error(source).as_deref(),
        Some(concat!(
            "***Parse Error***\n",
            "Encountered \"====\" at line 3, column 1 and token \"1\" \n",
            "\n",
            "Residual stack trace follows:\n",
            "Case Other Arm starting at line 2, column 7.\n",
            "Expression starting at line 2, column 7.\n",
            "Definition starting at line 2, column 1.\n",
            "Module body starting at line 2, column 1.\n",
            "Module definition starting at line 1, column 1.\n",
        ))
    );
}

#[test]
fn reports_nothing_for_a_module_whose_error_sany_finds_after_parsing() {
    let source = "---- MODULE Infix ----\nVARIABLE x\nOp == x @@ x\n====\n";
    assert_eq!(parse_error(source), None);
}

#[test]
fn the_parser_rejects_the_forms_that_sany_looks_ahead_in_another_way() {
    let rejected = [
        "{<<1, 2>> \\in S}",
        "{<<1, 2>> \\in S : TRUE}",
        "{<<a, <<b>> >> \\in S}",
        "{<<a, b>>[1] \\in S : c \\in S}",
        "{1 \\in S : c \\in S}",
        "<<{<<a>>_v}, 1>> \\in S",
        "{a, b \\in S}",
        "{S, a \\in S, 1}",
        "f[a \\in S]",
        "f[a, b \\in S]",
        "f[<<1, 2>> \\in S]",
        "[<<1, 2>> \\in S]_a",
        "1\nh[a \\in [b]_c] == 1",
        "1\nh[a \\in {<<b>>, [b]_c}] == 1",
        "1\nh[<<a>>, b \\in S] == 1",
        "[a \\in S, <<b>>, c \\in S |-> 1]",
        "{1 : a, <<b>> \\in S}",
        "\\A a \\in S, <<b>>, c \\in S : TRUE",
        "1\nTHEOREM TRUE BY DEF -.\nq == 1",
        "1\nUSE DEF I!~\nq == 1",
        "f +\n-. p == 1",
        "1\nASSUME -.p == TRUE",
        "/\\ r.\n k = 1\n     /\\ a",
        "1\n\"LOCAL\" y == 42",
        "1\n----\n MODULE In ----\n====",
        "1\n----MODULEy == 2",
        "1\n---- MODULE In ----\n====\n====\n` \"x",
        "LET I == INSTANCE N WITH c <- LET f[a \\in LET g == 1 IN {g}] == 1 IN f[1] IN I!d",
        "1\nh[a \\in LET g == 1 IN {g}] == 1",
        "1\nTHEOREM ASSUME = PROVE TRUE",
        "1\nTHEOREM T == ASSUME $, TRUE PROVE TRUE",
        "1\nLEMMA ASSUME \\in PROVE TRUE",
        "1\nTHEOREM ASSUME SUBSET PROVE TRUE",
        "1\nTHEOREM ASSUME = ! a PROVE b",
        "1\nTHEOREM ASSUME = . a PROVE b",
        "[]PROVED",
        "TRUE /\\ []ASSUMED",
        "a -|- b",
        "a!\"<<\"",
        "a!\">>\"",
        "a!\":\"",
        "a!\"@\"",
        "/\\ a\n     \"/\\\\\" b",
        "1\ny \"^+\" == 1",
        "1\ny \"'\" == 1",
        "1\n\"THEOREM\" TRUE",
    ];
    for text in rejected {
        let source = format!("---- MODULE M ----\nx == {text}\n====\n");
        assert!(parse_error(&source).is_some(), "SANY accepts {text}");
        assert!(
            parse_sany_module(&source, None, TlcVersion::Master).is_err(),
            "the parser accepts {text}"
        );
    }
    let source = "---- MODULEA ----\n---- MODULE M ----\nx == 1\n====\n";
    assert!(parse_error(source).is_some());
    assert!(parse_sany_module(source, None, TlcVersion::Master).is_err());
    // SANY takes the first of these for the root module.
    let source = "---- MODULEA ----\nx == 1\n====\n---- MODULE M ----\ny == 2\n====\n";
    assert_eq!(parse_error(source), None);
    assert!(parse_sany_module(source, None, TlcVersion::Master).is_err());

    let tokens: Vec<&str> = "<< << >> >> >>_v { { } } \\in \\in : , , a b S 1 [1] [b]_c f[ ] ' \
        \\cup = /\\ \\o ( ) @ TRUE \"<<\" \"(\" \":\" \"]_\" \"==\" \"LET\" \"THEOREM\" a.b \\A|c|\\in|S|: ~ |-> | [] [] ! . -|- PROVED ASSUMED \"/\\\\\""
        .split_ascii_whitespace()
        .collect();
    let starts = [
        "{ <<",
        "{ <<a>>",
        "{ << a, b >> \\in S",
        "{ <<1>>",
        "{ 1 \\in S",
        "{ a, b",
        "{ { a, b \\in S",
        "f [ a",
        "f [ <<1>>",
        "[ <<1>>",
        "[ a \\in S",
        "1\nh [ a \\in",
        "1\nh [ <<a>> \\in [b]",
    ];
    let ends = [
        "}",
        ">> }",
        ": c \\in S }",
        ">> \\in S }",
        "]",
        "|-> 1 ]",
        "]_a",
        "] == 1",
    ];
    let around = [
        (
            "1\nI == INSTANCE N WITH c <- LET f [ a \\in LET g == 1 IN",
            "] == 1 IN f[1]",
        ),
        (
            "1\nI == INSTANCE N WITH c <- LET f [ a \\in",
            "] == 1 IN f[1]",
        ),
        ("1\nTHEOREM ASSUME", "PROVE TRUE"),
        ("1\nTHEOREM ASSUME =", "a PROVE TRUE"),
        ("1\nTHEOREM T == ASSUME", ", TRUE PROVE TRUE"),
        (
            "1\nTHEOREM TRUE\n<1> SUFFICES ASSUME TRUE ,",
            "PROVE TRUE\n<1> QED",
        ),
    ];
    let preludes = [
        "",
        "",
        "",
        "---- MODULEA ----\n",
        "---- a MODULE ----\n",
        "x -----\n",
    ];
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut draw = |count: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        usize::try_from(state >> 33).unwrap() % count
    };
    let mut accepted = 0;
    for _ in 0..100_000 {
        let (start, end) = if draw(3) == 0 {
            around[draw(around.len())]
        } else {
            (starts[draw(starts.len())], ends[draw(ends.len())])
        };
        let prelude = preludes[draw(preludes.len())];
        let mut words = vec![prelude, "---- MODULE M ----\nx ==", start];
        for _ in 0..draw(7) {
            words.push(match tokens[draw(tokens.len())] {
                "\\A|c|\\in|S|:" => "\\A c \\in S :",
                "|" => "\n",
                token => token,
            });
        }
        words.push(end);
        words.push("\n====\n");
        let source = words.join(" ").trim_start().to_owned();
        if parse_sany_module(&source, None, TlcVersion::Master).is_ok() {
            accepted += 1;
            assert_eq!(parse_error(&source), None, "{source}");
        }
    }
    assert!(accepted > 1000, "{accepted}");
}
