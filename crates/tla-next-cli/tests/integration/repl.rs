//! The binary as TLC's REPL given one expression (`java -cp tla2tools.jar tlc2.REPL <expression>`),
//! against what `tlc2.REPL.processInput` at d8fb231 prints: the value's `toString`, or `Error
//! evaluating expression:` with the exception as the REPL words it, and exit 0 either way.

use std::process::{Command, Output};

const EOL: &str = if cfg!(windows) { "\r\n" } else { "\n" };

fn repl(arguments: &[&str]) -> Output {
    let directory = std::env::temp_dir().join(format!("tla-next-repl-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["-cp", "tla2tools.jar", "tlc2.REPL"])
        .args(arguments)
        .current_dir(&directory)
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
        .output()
        .expect("the binary runs")
}

fn printed(expression: &str) -> String {
    let output = repl(&[expression]);
    assert_eq!(
        (
            output.status.code(),
            String::from_utf8_lossy(&output.stderr).as_ref()
        ),
        (Some(0), ""),
        "{expression}"
    );
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn declined(arguments: &[&str]) -> String {
    let output = repl(arguments);
    assert_eq!(
        (
            output.status.code(),
            String::from_utf8_lossy(&output.stdout).as_ref()
        ),
        (Some(1), ""),
        "{arguments:?}"
    );
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn prints_a_value_as_tlc_words_it() {
    for (expression, value) in [
        ("1 + 1", "2"),
        ("2^10", "1024"),
        ("TRUE", "TRUE"),
        ("\"a\" \\o \"b\"", "\"ab\""),
        ("{3, 1, 2} \\cup {3}", "{1, 2, 3}"),
        ("{{2, 1}, {1}}", "{{1}, {1, 2}}"),
        ("1..100", "1..100"),
        ("1..0", "{}"),
        ("Nat", "Nat"),
        ("Seq({1})", "Seq({1})"),
        ("SUBSET {1, 2}", "{{}, {1}, {2}, {1, 2}}"),
        ("{1, 2} \\X {3}", "{<<1, 3>>, <<2, 3>>}"),
        ("{x \\in 1..10 : x % 2 = 0}", "{2, 4, 6, 8, 10}"),
        ("<<1, \"a\", {2}>>", "<<1, \"a\", {2}>>"),
        ("[b |-> 1, a |-> \"x\"]", "[b |-> 1, a |-> \"x\"]"),
        ("[x \\in 1..3 |-> x * x]", "<<1, 4, 9>>"),
        (
            "LET f[n \\in 0..3] == n * 2 IN f",
            "(0 :> 0 @@ 1 :> 2 @@ 2 :> 4 @@ 3 :> 6)",
        ),
        ("IF 1 < 2 THEN \"y\" ELSE \"n\"", "\"y\""),
    ] {
        assert_eq!(printed(expression), format!("{value}{EOL}"), "{expression}");
    }
}

#[test]
fn prints_products_of_enumerations_without_comparing_any() {
    for (expression, value) in [
        ("[{Any} -> {2, 1}]", "{(ANY :> 1), (ANY :> 2)}"),
        ("{Any} \\X {2, 1}", "{<<ANY, 1>>, <<ANY, 2>>}"),
        (
            "[x: {Any}, y: {2, 1}]",
            "{[x |-> ANY, y |-> 1], [x |-> ANY, y |-> 2]}",
        ),
        ("[{Any} -> 1..2000]", "[{ANY} -> 1..2000]"),
        (r#"[{} -> {"λ" :> 2}]"#, "{<<>>}"),
    ] {
        assert_eq!(printed(expression), format!("{value}{EOL}"), "{expression}");
    }
}

#[test]
fn prints_functions_whose_non_field_names_are_known() {
    for (expression, value) in [
        (r#"("λ" :> 2) @@ ("!" :> 1)"#, r#"("λ" :> 2 @@ "!" :> 1)"#),
        (r#""WF_λ" :> 2"#, r#"("WF_λ" :> 2)"#),
        (r#""SF_λ" :> 2"#, r#"("SF_λ" :> 2)"#),
    ] {
        assert_eq!(printed(expression), format!("{value}{EOL}"), "{expression}");
    }
}

#[test]
fn evaluates_with_the_modules_the_repl_extends() {
    for (expression, value) in [
        // Sequences, FiniteSets, Bags and TLC, and the Integers that Reals extends.
        ("<<1, 2>> \\o <<3>>", "<<1, 2, 3>>"),
        ("Len(<<1>>)", "1"),
        ("Cardinality({1})", "1"),
        ("SetToBag({1})", "<<1>>"),
        ("(1 :> 2) @@ (3 :> 4)", "(1 :> 2 @@ 3 :> 4)"),
        ("SortSeq(<<3, 1>>, <)", "<<1, 3>>"),
        ("ToString(3)", "\"3\""),
        ("-5 % 3", "1"),
    ] {
        assert_eq!(printed(expression), format!("{value}{EOL}"), "{expression}");
    }
}

#[test]
fn prints_a_failed_evaluation_on_one_line_without_its_place() {
    for (expression, message) in [
        (
            "23 = TRUE",
            "Attempted to check equality of integer 23 with non-integer: TRUE",
        ),
        (
            "23 \\/ TRUE",
            "Attempted to evaluate an expression of form P \\/ Q when P was an integer.",
        ),
        (
            "CHOOSE x \\in Nat : x = 4",
            "Attempted to compute the value of an expression of form CHOOSE x \\in S: P, but S was not enumerable.",
        ),
    ] {
        assert_eq!(
            printed(expression),
            format!("Error evaluating expression: '{expression}'{EOL}{message}{EOL}")
        );
    }
}

#[test]
fn prints_an_eval_exception_as_java_words_it() {
    for (expression, message) in [
        ("1 \\div 0", "The second argument of \\div is 0."),
        (
            "Head(<<>>)",
            "Attempted to apply Head to the empty sequence.",
        ),
        (
            "Assert(FALSE, \"boo\")",
            "The first argument of Assert evaluated to FALSE; the second argument was:\n\"boo\"",
        ),
    ] {
        assert_eq!(
            printed(expression),
            format!(
                "Error evaluating expression: '{expression}'{EOL}tlc2.tool.EvalException: {message}{EOL}"
            )
        );
    }
}

#[test]
fn prints_the_errors_of_an_expression_sany_rejects() {
    assert_eq!(
        printed("x + y"),
        format!(
            "Error evaluating expression: 'x + y'{EOL}[line 6, col 14 to line 6, col 14 of module tlarepl\n\nUnknown operator: `x'., line 6, col 18 to line 6, col 18 of module tlarepl\n\nUnknown operator: `y'.]{EOL}"
        )
    );
    assert_eq!(
        printed("1 +"),
        format!(
            "Error evaluating expression: '1 +'{EOL}[In module tlarepl\n\nCould not parse module tlarepl from file tlarepl.tla]{EOL}"
        )
    );
}

#[test]
fn declines_what_it_does_not_follow() {
    for (arguments, reason) in [
        (
            &["PrintT([i \\in 1..40 |-> i * 1000000])"][..],
            "the REPL on a print of a value TLC's printer breaks",
        ),
        (
            &[r#"[{Any} -> {"λ" :> 2}]"#][..],
            "the REPL on a value whose text the evaluator doesn't know",
        ),
        (&["UNION 1"][..], "the REPL on a value TLC fails to print"),
        (
            &["UNION {Nat}"][..],
            "the REPL on a value TLC fails to print",
        ),
        (
            &["TLCGet(\"revision\")"][..],
            "the REPL: TLCGet(\"revision\"), which reads the clock, how TLC was built or the names of the lines before",
        ),
    ] {
        assert_eq!(
            declined(arguments),
            format!("tla-next: not native yet: {reason}\n")
        );
    }
}

#[test]
fn evaluates_a_definition_with_parameters() {
    for (expression, value) in [
        ("LET Op(x) == x + 1 IN Op(2)", "3"),
        ("LET F(x, y) == x \\cup y IN F({1}, {2})", "{1, 2}"),
        ("1 Op(x) == x + 1", "1"),
    ] {
        assert_eq!(printed(expression), format!("{value}{EOL}"), "{expression}");
    }
}

#[test]
fn reads_and_sets_registers_as_tlc_s_main_thread_without_a_checker() {
    const TLC_GET: &str = "public static tlc2.value.impl.Value tlc2.module.TLCGetSet.TLCGetEval(tlc2.tool.impl.Tool,tla2sany.semantic.ExprOrOpArgNode[],tlc2.util.Context,tlc2.tool.TLCState,tlc2.tool.TLCState,int,tlc2.tool.coverage.CostModel)";
    const TLC_SET: &str = "public static tlc2.value.impl.Value tlc2.module.TLCGetSet.TLCSet(tlc2.value.impl.Value,tlc2.value.impl.Value)";
    for (expression, value) in [
        ("TLCGet(\"level\")", "1".to_owned()),
        (
            "TLCGet(\"action\")",
            "[name |-> \"UnnamedAction\", location |-> [beginLine |-> 0, beginColumn |-> 0, endLine |-> 0, endColumn |-> 0, module |-> \"--TLA+ BUILTINS--\"]]".to_owned(),
        ),
        ("TLCGet(\"-Dfoo\")", "\"-Dfoo\"".to_owned()),
        ("TLCSet(\"exit\", TRUE)", "TRUE".to_owned()),
        ("TLCSet(\"-Dfoo\", 3) => TLCGet(\"-Dfoo\") = \"3\"", "TRUE".to_owned()),
        (
            "TLCGet(1)",
            format!("Error evaluating expression: 'TLCGet(1)'{EOL}[{TLC_GET}, TLCGet(1) was undefined.]"),
        ),
        (
            "TLCGet(-1)",
            format!(
                "Error evaluating expression: 'TLCGet(-1)'{EOL}[{TLC_GET}, The argument of TLCGet should be a nonnegative integer, but instead it is:\n-1]"
            ),
        ),
        (
            "TLCSet(1, 2)",
            format!(
                "Error evaluating expression: 'TLCSet(1, 2)'{EOL}tlc2.tool.EvalException: Attempted to apply the operator overridden by the Java method\n{TLC_SET},\nbut it produced the following error:\nCannot invoke \"tlc2.tool.Simulator.setAllValues(int, tlc2.value.IValue)\" because \"tlc2.TLCGlobals.simulator\" is null"
            ),
        ),
        (
            "TLCSet(-1, 2)",
            format!(
                "Error evaluating expression: 'TLCSet(-1, 2)'{EOL}tlc2.tool.EvalException: The first argument of TLCSet should be a nonnegative integer, but instead it is:\n-1"
            ),
        ),
        (
            "TLCSet(\"-D\", 1)",
            format!("Error evaluating expression: 'TLCSet(\"-D\", 1)'{EOL}[{TLC_SET}, key can't be empty]"),
        ),
        ("JavaTime > 0", "TRUE".to_owned()),
    ] {
        assert_eq!(printed(expression), format!("{value}{EOL}"), "{expression}");
    }
}

#[test]
fn draws_from_the_generator_tlc_seeds_with_0() {
    for (expression, value) in [
        ("RandomElement(1..100)", "25".to_owned()),
        (
            "<<RandomElement(1..100), RandomElement(1..100)>>",
            "<<64, 56>>".to_owned(),
        ),
        ("RandomSubset(3, 1..20)", "{12, 14, 16}".to_owned()),
        (
            "RandomElement({})",
            format!(
                "Error evaluating expression: 'RandomElement({{}})'{EOL}[public static tlc2.value.impl.Value tlc2.module.TLC.RandomElement(tlc2.value.impl.Value), Index 0 out of bounds for length 0]"
            ),
        ),
    ] {
        assert_eq!(printed(expression), format!("{value}{EOL}"), "{expression}");
    }
}

#[test]
fn prints_no_warning_tlc_keeps_in_tool_mode() {
    assert_eq!(
        printed("[[x \\in 1..2 |-> x] EXCEPT ![3] = 1]"),
        format!("<<1, 2>>{EOL}")
    );
}

#[test]
fn prints_a_failure_tlc_reports_by_its_parameters_as_an_array() {
    for (expression, message) in [
        (
            "1 + \"a\"",
            "[public static tlc2.value.impl.IntValue tlc2.module.Integers.Plus(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue), Cannot cast tlc2.value.impl.StringValue to tlc2.value.impl.IntValue]",
        ),
        (
            "replvar + 1",
            "[replvar, line 6, col 14 to line 6, col 20 of module tlarepl]",
        ),
        ("1 CONSTANTS C, D", "[C]"),
        ("<<1.5, 2.25>>", "[1.5]"),
    ] {
        assert_eq!(
            printed(expression),
            format!("Error evaluating expression: '{expression}'{EOL}{message}{EOL}")
        );
    }
}

#[test]
fn prints_the_failure_of_a_value_tlc_fails_to_print() {
    for expression in ["{1, \"a\"}", "<<{1, \"a\"}>>"] {
        assert_eq!(
            printed(expression),
            format!(
                "Error evaluating expression: '{expression}'{EOL}Attempted to compare string \"a\" with non-string: 1{EOL}"
            )
        );
    }
}

#[test]
fn declines_to_read_a_system_property_the_command_line_sets() {
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args([
            "-Dfoo=1",
            "-cp",
            "tla2tools.jar",
            "tlc2.REPL",
            "TLCGet(\"-Dfoo\")",
        ])
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
        .output()
        .expect("the binary runs");
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "tla-next: not native yet: the REPL: TLCGet of the system property foo, which the command line sets\n"
    );
}

#[test]
fn declines_to_read_a_system_property_the_command_line_sets_by_a_computed_key() {
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args([
            "-Dfoo=1",
            "-cp",
            "tla2tools.jar",
            "tlc2.REPL",
            "IF TLCGet(\"level\") = 1 THEN TLCGet(\"-Df\" \\o \"oo\") ELSE replvar",
        ])
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
        .output()
        .expect("the binary runs");
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "tla-next: not native yet: the REPL: TLCGet of the system property foo, which the command line sets\n"
    );
}

#[test]
fn reads_a_system_property_the_command_line_sets_once_tlcset_sets_it() {
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args([
            "-Dfoo=1",
            "-cp",
            "tla2tools.jar",
            "tlc2.REPL",
            "<<TLCSet(\"-Dfoo\", 7), TLCGet(\"-Df\" \\o \"oo\")>>",
        ])
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
        .output()
        .expect("the binary runs");
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        format!("<<TRUE, \"7\">>{EOL}")
    );
}

#[test]
fn declines_a_class_path_that_may_hold_the_community_modules() {
    let class_path = std::env::join_paths(["tla2tools.jar", "CommunityModules-deps.jar"]).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .arg("-cp")
        .arg(class_path)
        .args(["tlc2.REPL", "1"])
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
        .output()
        .expect("the binary runs");
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "tla-next: not native yet: the REPL with a class path beyond the jar, which may hold the Community Modules\n"
    );
}

#[test]
fn prints_what_the_expression_prints_before_its_value_and_after_its_failure() {
    assert_eq!(printed("Print(1, 2)"), format!("1  2\n2{EOL}"));
    assert_eq!(
        printed("PrintT(\"hi\") /\\ PrintT({2, 1})"),
        format!("\"hi\"\n{{1, 2}}\nTRUE{EOL}")
    );
    assert_eq!(
        printed("PrintT(1) /\\ Assert(FALSE, \"x\")"),
        format!(
            "Error evaluating expression: 'PrintT(1) /\\ Assert(FALSE, \"x\")'{EOL}tlc2.tool.EvalException: The first argument of Assert evaluated to FALSE; the second argument was:\n\"x\"{EOL}1\n"
        )
    );
}

#[cfg(windows)]
#[test]
fn declines_a_session_on_windows() {
    assert_eq!(
        declined(&[]),
        "tla-next: not native yet: the REPL's session on Windows\n"
    );
}

#[cfg(not(windows))]
#[test]
fn reads_a_session_from_input_that_is_no_terminal() {
    use std::io::Write as _;
    let directory = std::env::temp_dir().join(format!("tla-next-repl-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let mut session = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["-cp", "tla2tools.jar", "tlc2.REPL"])
        .current_dir(&directory)
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
        .env("TERM", "dumb")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("the binary runs");
    session
        .stdin
        .take()
        .expect("an input")
        .write_all(b"1+1\nfoo\nPrintT(3)\n2")
        .expect("the lines");
    let output = session.wait_with_output().expect("the session ends");
    let out = String::from_utf8_lossy(&output.stdout);
    let (_, replies) = out
        .split_once("Enter a constant-level TLA+ expression.\n")
        .expect("the welcome");
    assert_eq!(
        replies,
        "(tla+) 2\n(tla+) Error evaluating expression: 'foo'\n[line 6, col 14 to line 6, col 16 of module tlarepl\n\nUnknown operator: `foo'.]\n(tla+) 3\nTRUE\n(tla+) "
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "Warning: ignoring partial line '2'\n"
    );
    assert_eq!(output.status.code(), Some(0));
}

#[test]
fn declines_where_tlc_reads_a_configuration_of_the_working_directory() {
    let directory = std::env::temp_dir().join(format!("tla-next-repl-cfg-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    std::fs::write(directory.join("tlarepl.cfg"), "INIT nope\nNEXT replnext\n")
        .expect("the configuration");
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["-cp", "tla2tools.jar", "tlc2.REPL", "1 + 1"])
        .current_dir(&directory)
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
        .output()
        .expect("the binary runs");
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(String::from_utf8_lossy(&output.stdout), "");
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "tla-next: not native yet: the REPL where a tlarepl.cfg is\n"
    );
}

#[cfg(not(windows))]
#[test]
fn ends_a_session_at_a_record_whose_fields_the_lines_before_it_may_reorder() {
    use std::io::Write as _;
    let directory = std::env::temp_dir().join(format!("tla-next-repl-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let mut session = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["-cp", "tla2tools.jar", "tlc2.REPL"])
        .current_dir(&directory)
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
        .env("TERM", "dumb")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("the binary runs");
    // TLC prints `[a |-> 2, bb |-> 1]` for the second line here, and `[bb |-> 1, a |-> 2]` for
    // it as a session's first.
    session
        .stdin
        .take()
        .expect("an input")
        .write_all(b"PrintT([bb |-> 1, a |-> 2])\nPrintT([bb |-> 1, a |-> 2])\n")
        .expect("the lines");
    let output = session.wait_with_output().expect("the session ends");
    let out = String::from_utf8_lossy(&output.stdout);
    let (_, replies) = out
        .split_once("Enter a constant-level TLA+ expression.\n")
        .expect("the welcome");
    assert_eq!(replies, "(tla+) [bb |-> 1, a |-> 2]\nTRUE\n(tla+) \n");
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "tla-next: not native yet: the REPL on a record of several fields after a session's first line\n"
    );
    assert_eq!(output.status.code(), Some(1));
}

#[cfg(not(windows))]
#[test]
fn runs_a_later_line_whose_records_of_several_fields_never_print() {
    use std::io::Write as _;
    let directory =
        std::env::temp_dir().join(format!("tla-next-repl-selected-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let mut session = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["-cp", "tla2tools.jar", "tlc2.REPL"])
        .current_dir(&directory)
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
        .env("TERM", "dumb")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("the binary runs");
    // A selected field prints the same whatever order TLC holds the fields in; the record itself
    // doesn't.
    session
        .stdin
        .take()
        .expect("an input")
        .write_all(b"0\n[bb |-> 1, a |-> 2].a\n<<[bb |-> 1, a |-> 2]>>\n")
        .expect("the lines");
    let output = session.wait_with_output().expect("the session ends");
    let out = String::from_utf8_lossy(&output.stdout);
    let (_, replies) = out
        .split_once("Enter a constant-level TLA+ expression.\n")
        .expect("the welcome");
    assert_eq!(replies, "(tla+) 0\n(tla+) 2\n(tla+) \n");
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "tla-next: not native yet: the REPL on a record of several fields after a session's first line\n"
    );
    assert_eq!(output.status.code(), Some(1));
}

#[cfg(not(windows))]
#[test]
fn keeps_the_generator_and_the_system_properties_from_line_to_line() {
    use std::io::Write as _;
    let directory = std::env::temp_dir().join(format!("tla-next-repl-held-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let mut session = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["-cp", "tla2tools.jar", "tlc2.REPL"])
        .current_dir(&directory)
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
        .env("TERM", "dumb")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("the binary runs");
    session
        .stdin
        .take()
        .expect("an input")
        .write_all(
            b"RandomElement(1..100)\n\
              RandomElement(1..100)\n\
              TLCSet(\"-Dfoo\", 7)\n\
              TLCGet(\"-Dfoo\")\n\
              LET Op(x) == x * 2 IN Op(RandomElement(1..9))\n\
              1 + \"a\"\n\
              replvar\n\
              TLCSet(1, 2)\n\
              <<1, {3, 2}, \"x\">>\n\
              {1, \"a\"}\n\
              TLCGet(\"-Dbar\")\n",
        )
        .expect("the lines");
    let output = session.wait_with_output().expect("the session ends");
    let out = String::from_utf8_lossy(&output.stdout);
    let (_, replies) = out
        .split_once("Enter a constant-level TLA+ expression.\n")
        .expect("the welcome");
    assert_eq!(
        replies,
        "(tla+) 25\n\
         (tla+) 56\n\
         (tla+) TRUE\n\
         (tla+) \"7\"\n\
         (tla+) 6\n\
         (tla+) Error evaluating expression: '1 + \"a\"'\n\
         [public static tlc2.value.impl.IntValue tlc2.module.Integers.Plus(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue), Cannot cast tlc2.value.impl.StringValue to tlc2.value.impl.IntValue]\n\
         (tla+) Error evaluating expression: 'replvar'\n\
         [replvar, line 6, col 14 to line 6, col 20 of module tlarepl]\n\
         (tla+) Error evaluating expression: 'TLCSet(1, 2)'\n\
         tlc2.tool.EvalException: Attempted to apply the operator overridden by the Java method\n\
         public static tlc2.value.impl.Value tlc2.module.TLCGetSet.TLCSet(tlc2.value.impl.Value,tlc2.value.impl.Value),\n\
         but it produced the following error:\n\
         Cannot invoke \"tlc2.tool.Simulator.setAllValues(int, tlc2.value.IValue)\" because \"tlc2.TLCGlobals.simulator\" is null\n\
         (tla+) <<1, {2, 3}, \"x\">>\n\
         (tla+) Error evaluating expression: '{1, \"a\"}'\n\
         Attempted to compare string \"a\" with non-string: 1\n\
         (tla+) \"-Dbar\"\n\
         (tla+) "
    );
    assert_eq!(String::from_utf8_lossy(&output.stderr), "");
    assert_eq!(output.status.code(), Some(0));
}

#[cfg(not(windows))]
#[test]
fn ends_a_session_at_the_action_after_its_first_line() {
    use std::io::Write as _;
    let directory =
        std::env::temp_dir().join(format!("tla-next-repl-action-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let mut session = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["-cp", "tla2tools.jar", "tlc2.REPL"])
        .current_dir(&directory)
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
        .env("TERM", "dumb")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("the binary runs");
    session
        .stdin
        .take()
        .expect("an input")
        .write_all(b"1\nTLCGet(\"action\")\n")
        .expect("the lines");
    let output = session.wait_with_output().expect("the session ends");
    let out = String::from_utf8_lossy(&output.stdout);
    let (_, replies) = out
        .split_once("Enter a constant-level TLA+ expression.\n")
        .expect("the welcome");
    assert_eq!(replies, "(tla+) 1\n(tla+) \n");
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "tla-next: not native yet: the REPL: TLCGet(\"action\"), which reads the clock, how TLC was built or the names of the lines before\n"
    );
    assert_eq!(output.status.code(), Some(1));
}

#[cfg(not(windows))]
#[test]
fn preserves_unpaired_surrogate_property_keys() {
    use std::io::Write as _;
    let directory =
        std::env::temp_dir().join(format!("tla-next-repl-surrogate-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let mut session = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["-cp", "tla2tools.jar", "tlc2.REPL"])
        .current_dir(&directory)
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
        .env("TERM", "dumb")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("the binary runs");
    session
        .stdin
        .take()
        .expect("an input")
        .write_all(
            "LET k == \"-D\" \\o SubSeq(\"😀\", 1, 1) IN <<TLCSet(k, 7), TLCGet(k), TLCGet(\"-D\u{fffd}\")>>\n"
                .as_bytes(),
        )
        .expect("the lines");
    let output = session.wait_with_output().expect("the session ends");
    let out = String::from_utf8_lossy(&output.stdout);
    let (_, replies) = out
        .split_once("Enter a constant-level TLA+ expression.\n")
        .expect("the welcome");
    assert_eq!(replies, "(tla+) <<TRUE, \"7\", \"-D\u{fffd}\">>\n(tla+) ");
    assert_eq!(String::from_utf8_lossy(&output.stderr), "");
    assert_eq!(output.status.code(), Some(0));
}
