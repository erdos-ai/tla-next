//! The binary as TLC's REPL given one expression (`java -cp tla2tools.jar tlc2.REPL <expression>`),
//! against what `tlc2.REPL.processInput` at d8fb231 prints: the value's `toString`, or `Error
//! evaluating expression:` with the exception as the REPL words it, and exit 0 either way.

use std::process::{Command, Output};

const EOL: &str = if cfg!(windows) { "\r\n" } else { "\n" };

fn repl(arguments: &[&str]) -> Output {
    let directory = std::env::temp_dir().join(format!("prove-it-repl-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    Command::new(env!("CARGO_BIN_EXE_prove-it"))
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
            &["TLCGet(\"level\")"][..],
            "the REPL on TLCGet, which reads or changes what the REPL holds",
        ),
        (
            &["RandomElement({1, 2})"][..],
            "the REPL on RandomElement, which reads or changes what the REPL holds",
        ),
        (
            &["{1, \"a\"}"][..],
            "the REPL on a value TLC fails to print",
        ),
        (&["UNION 1"][..], "the REPL on a value TLC fails to print"),
        (
            &["UNION {Nat}"][..],
            "the REPL on a value TLC fails to print",
        ),
        (
            &["1 + \"a\""][..],
            "the REPL on a failure TLC reports by its parameters",
        ),
    ] {
        assert_eq!(
            declined(arguments),
            format!("prove-it: not native yet: {reason}\n")
        );
    }
}

#[test]
fn declines_a_class_path_that_may_hold_the_community_modules() {
    let class_path = std::env::join_paths(["tla2tools.jar", "CommunityModules-deps.jar"]).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_prove-it"))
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
        "prove-it: not native yet: the REPL with a class path beyond the jar, which may hold the Community Modules\n"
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
        "prove-it: not native yet: the REPL's session on Windows\n"
    );
}

#[cfg(not(windows))]
#[test]
fn reads_a_session_from_input_that_is_no_terminal() {
    use std::io::Write as _;
    let directory = std::env::temp_dir().join(format!("prove-it-repl-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let mut session = Command::new(env!("CARGO_BIN_EXE_prove-it"))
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
    let directory = std::env::temp_dir().join(format!("prove-it-repl-cfg-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    std::fs::write(directory.join("tlarepl.cfg"), "INIT nope\nNEXT replnext\n")
        .expect("the configuration");
    let output = Command::new(env!("CARGO_BIN_EXE_prove-it"))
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
        "prove-it: not native yet: the REPL where a tlarepl.cfg is\n"
    );
}

#[cfg(not(windows))]
#[test]
fn ends_a_session_at_a_record_whose_fields_the_lines_before_it_may_reorder() {
    use std::io::Write as _;
    let directory = std::env::temp_dir().join(format!("prove-it-repl-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let mut session = Command::new(env!("CARGO_BIN_EXE_prove-it"))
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
        "prove-it: not native yet: the REPL on a record of several fields after a session's first line\n"
    );
    assert_eq!(output.status.code(), Some(1));
}

#[cfg(not(windows))]
#[test]
fn runs_a_later_line_whose_records_of_several_fields_never_print() {
    use std::io::Write as _;
    let directory =
        std::env::temp_dir().join(format!("prove-it-repl-selected-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("a directory");
    let mut session = Command::new(env!("CARGO_BIN_EXE_prove-it"))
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
        "prove-it: not native yet: the REPL on a record of several fields after a session's first line\n"
    );
    assert_eq!(output.status.code(), Some(1));
}
