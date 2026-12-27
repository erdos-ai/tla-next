use std::fs;
use std::io::{BufRead, BufReader, Read};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdout, Command, Stdio};
use std::time::Duration;

use tla_dap::{json::Json, wire};

struct Check {
    child: Child,
    stdout: BufReader<ChildStdout>,
    directory: PathBuf,
}

impl Check {
    fn start(module: &str, config: &str, args: &[&str]) -> (Self, Client) {
        let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/debugger");
        let thread = std::thread::current();
        let test = thread.name().unwrap_or(config).replace("::", "-");
        let directory =
            std::env::temp_dir().join(format!("tla-next-dap-{}-{test}", std::process::id()));
        fs::create_dir_all(&directory).unwrap();
        for file in fs::read_dir(fixtures).unwrap() {
            let file = file.unwrap();
            fs::copy(file.path(), directory.join(file.file_name())).unwrap();
        }
        let mut child = Command::new(env!("CARGO_BIN_EXE_tla-next"))
            .args(args)
            .args([
                "-debugger",
                "port=0",
                "-deadlock",
                "-noGenerateSpecTE",
                "-config",
                config,
                module,
            ])
            .env_remove("TLA_NEXT_DEBUGGER")
            .current_dir(&directory)
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        let mut check = Check {
            child,
            stdout,
            directory,
        };
        let port = loop {
            let mut line = String::new();
            assert_ne!(
                check.stdout.read_line(&mut line).unwrap(),
                0,
                "no listening line"
            );
            if let Some(port) = line.strip_prefix("Debugger is listening on 0.0.0.0/0.0.0.0:") {
                break port.trim().parse::<u16>().unwrap();
            }
        };
        let stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(30)))
            .unwrap();
        let mut client = Client {
            input: BufReader::new(stream.try_clone().unwrap()),
            stream,
            seq: 0,
            events: Vec::new(),
            output: String::new(),
        };
        client.request(
            "initialize",
            Json::object([("adapterID", Json::str("tlaplus"))]),
        );
        client.request("launch", Json::object([]));
        client.event("initialized");
        loop {
            client.event("stopped");
            if !client.frames().is_empty() {
                client.events.clear();
                break;
            }
        }
        (check, client)
    }

    fn finish(&mut self, expected: i32, message: &str) {
        let mut output = String::new();
        self.stdout.read_to_string(&mut output).unwrap();
        assert_eq!(
            self.child.wait().unwrap().code(),
            Some(expected),
            "{output}"
        );
        assert!(output.contains(message), "{output}");
    }
}

impl Drop for Check {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = fs::remove_dir_all(&self.directory);
    }
}

struct Client {
    input: BufReader<TcpStream>,
    stream: TcpStream,
    seq: i64,
    events: Vec<Json>,
    output: String,
}

impl Client {
    fn read(&mut self) -> Json {
        let msg = wire::read_message(&mut self.input)
            .expect("DAP read")
            .expect("debugger disconnected");
        if msg.get("event").and_then(Json::as_str) == Some("output") {
            self.output.push_str(
                msg.get("body")
                    .unwrap()
                    .get("output")
                    .unwrap()
                    .as_str()
                    .unwrap(),
            );
        }
        msg
    }

    fn request(&mut self, command: &str, args: Json) -> Json {
        let msg = self.respond(command, args);
        assert_eq!(msg.get("success"), Some(&Json::Bool(true)), "{msg:?}");
        msg.get("body").cloned().unwrap_or(Json::Null)
    }

    fn refused(&mut self, command: &str, args: Json) -> String {
        let msg = self.respond(command, args);
        assert_eq!(msg.get("success"), Some(&Json::Bool(false)), "{msg:?}");
        msg.get("message").unwrap().as_str().unwrap().to_string()
    }

    fn respond(&mut self, command: &str, args: Json) -> Json {
        self.seq += 1;
        wire::write_message(
            &mut self.stream,
            &Json::object([
                ("seq", Json::int(self.seq)),
                ("type", Json::str("request")),
                ("command", Json::str(command)),
                ("arguments", args),
            ]),
        )
        .unwrap();
        loop {
            let msg = self.read();
            if msg.get("request_seq").and_then(Json::as_i64) == Some(self.seq) {
                return msg;
            }
            self.events.push(msg);
        }
    }

    fn event(&mut self, name: &str) -> Json {
        loop {
            if let Some(i) = self
                .events
                .iter()
                .position(|m| m.get("event").and_then(Json::as_str) == Some(name))
            {
                return self
                    .events
                    .remove(i)
                    .get("body")
                    .cloned()
                    .unwrap_or(Json::Null);
            }
            let msg = self.read();
            self.events.push(msg);
        }
    }

    fn breakpoints(&mut self, file: &str, points: Vec<Json>) -> Json {
        self.request(
            "setBreakpoints",
            Json::object([
                ("source", Json::object([("name", Json::str(file))])),
                ("breakpoints", Json::Array(points)),
            ]),
        )
    }

    fn resume(&mut self, command: &str) -> Json {
        self.resume_with(command, Json::object([("threadId", Json::int(0))]))
    }

    fn goto_state(&mut self, state: &Json) -> Json {
        let reference = state.get("variablesReference").unwrap().clone();
        self.resume_with(
            "tlaplus/gotoState",
            Json::object([("variablesReference", reference)]),
        )
    }

    fn resume_with(&mut self, command: &str, args: Json) -> Json {
        self.request(command, args);
        // Launch can announce an earlier stop. A new halt follows the resume response.
        self.events
            .retain(|event| event.get("event").and_then(Json::as_str) != Some("stopped"));
        self.event("stopped")
    }

    fn frames(&mut self) -> Vec<Json> {
        self.request("stackTrace", Json::object([("threadId", Json::int(0))]))
            .get("stackFrames")
            .unwrap()
            .as_array()
            .to_vec()
    }

    fn scopes(&mut self, frame: &Json) -> Vec<Json> {
        self.request(
            "scopes",
            Json::object([("frameId", frame.get("id").unwrap().clone())]),
        )
        .get("scopes")
        .unwrap()
        .as_array()
        .to_vec()
    }

    fn exception_filter(&mut self, filter: &str, condition: &str) {
        self.request(
            "setExceptionBreakpoints",
            Json::object([
                ("filters", Json::Array(vec![Json::str(filter)])),
                (
                    "filterOptions",
                    Json::Array(vec![Json::object([
                        ("filterId", Json::str(filter)),
                        ("condition", Json::str(condition)),
                    ])]),
                ),
            ]),
        );
    }

    fn variables(&mut self, reference: &Json) -> Vec<Json> {
        self.request(
            "variables",
            Json::object([(
                "variablesReference",
                reference.get("variablesReference").unwrap().clone(),
            )]),
        )
        .get("variables")
        .unwrap()
        .as_array()
        .to_vec()
    }

    fn evaluate(&mut self, frame: &Json, context: &str, expression: &str) -> Json {
        self.request(
            "evaluate",
            Json::object([
                ("frameId", frame.get("id").unwrap().clone()),
                ("context", Json::str(context)),
                ("expression", Json::str(expression)),
            ]),
        )
    }
}

fn named<'a>(entries: &'a [Json], name: &str) -> &'a Json {
    entries
        .iter()
        .find(|e| e.get("name").and_then(Json::as_str) == Some(name))
        .unwrap_or_else(|| panic!("{name} missing from {entries:?}"))
}

fn assert_value(value: &Json, expected: &str) {
    assert_eq!(
        value.get("value").and_then(Json::as_str),
        Some(expected),
        "{value:?}"
    );
}

fn position(frame: &Json) -> [i64; 3] {
    ["line", "column", "endColumn"].map(|k| frame.get(k).unwrap().as_i64().unwrap())
}

#[test]
fn evaluates_in_modules_that_are_not_utf_8() {
    let (mut check, mut client) = Check::start("Latin1.tla", "Latin1.cfg", &[]);
    let response = client.breakpoints("Latin1.tla", vec![Json::object([("line", Json::int(9))])]);
    let breakpoint = &response.get("breakpoints").unwrap().as_array()[0];
    assert_eq!(breakpoint.get("verified"), Some(&Json::Bool(true)));
    client.request("configurationDone", Json::object([]));
    client.resume("continue");
    let frame = &client.frames()[0];
    for (expression, value) in [("S", "{1, 2}"), ("Limit + Two", "7")] {
        let result = client.evaluate(frame, "watch", expression);
        assert_eq!(result.get("result").and_then(Json::as_str), Some(value));
    }
    let scopes = client.scopes(frame);
    assert_value(
        named(&client.variables(named(&scopes, "Constants")), "Limit"),
        "5",
    );
    client.breakpoints("Latin1.tla", Vec::new());
    client.request("disconnect", Json::object([]));
    check.finish(0, "3 distinct states found");
}

#[test]
fn inspects_a_conditional_breakpoint_and_steps_through_its_expression() {
    let (mut check, mut client) = Check::start("M.tla", "M.cfg", &[]);
    let invalid = client.breakpoints(
        "M.tla",
        vec![Json::object([
            ("line", Json::int(8)),
            ("condition", Json::str("UnknownName")),
        ])],
    );
    let invalid = &invalid.get("breakpoints").unwrap().as_array()[0];
    assert_eq!(invalid.get("verified"), Some(&Json::Bool(false)));
    assert!(
        invalid
            .get("message")
            .unwrap()
            .as_str()
            .unwrap()
            .contains("Semantic error while parsing breakpoint expression")
    );
    let response = client.breakpoints(
        "M.tla",
        vec![
            Json::object([("line", Json::int(8)), ("condition", Json::str("v = 1"))]),
            Json::object([("line", Json::int(10))]),
        ],
    );
    let breakpoints = response.get("breakpoints").unwrap().as_array();
    assert_eq!(breakpoints.len(), 2);
    assert_eq!(breakpoints[0].get("verified"), Some(&Json::Bool(true)));
    assert_eq!(breakpoints[1].get("verified"), Some(&Json::Bool(false)));
    client.request("configurationDone", Json::object([]));
    client.resume("continue");
    let frames = client.frames();
    let frame = &frames[0];
    assert_eq!(position(frame), [8, 5, 14]);
    let initial = frames.last().unwrap();
    assert_eq!(position(initial), [5, 9, 14]);
    let ancestor = client.evaluate(initial, "watch", "x");
    assert_eq!(ancestor.get("result").and_then(Json::as_str), Some("0"));
    assert_eq!(
        frame
            .get("source")
            .unwrap()
            .get("name")
            .and_then(Json::as_str),
        Some("M")
    );
    let scopes = client.scopes(frame);
    let locals = client.variables(named(&scopes, "Context"));
    let v = named(&locals, "v");
    assert_value(v, "1");
    assert_eq!(
        v.get("type").and_then(Json::as_str),
        Some("IntValue: an integer")
    );
    assert_value(
        named(&client.variables(named(&scopes, "Constants")), "Limit"),
        "5",
    );
    for (scope, value) in [("State", "1"), ("Trace", "0")] {
        let states = client.variables(named(&scopes, scope));
        let fields = client.variables(&states[0]);
        assert_value(named(&fields, "x"), value);
    }

    let hover = client.evaluate(frame, "hover", "tlaplus:///M.tla?v#8%205%208%205");
    assert_eq!(hover.get("result").and_then(Json::as_str), Some("1"));
    assert_eq!(
        hover.get("type").and_then(Json::as_str),
        Some("IntValue: an integer")
    );
    let watch = client.evaluate(frame, "watch", "v + Limit");
    assert_eq!(watch.get("result").and_then(Json::as_str), Some("6"));
    let record = client.evaluate(frame, "repl", "[before |-> x, after |-> x + 1]");
    let fields = client.variables(&record);
    assert_value(named(&fields, "before"), "1");
    assert_value(named(&fields, "after"), "2");

    client.breakpoints("M.tla", vec![]);
    client.resume("stepIn");
    let child = client.frames();
    assert_eq!(position(&child[0]), [8, 5, 6]);
    assert_eq!(position(&child[1]), position(frame));
    client.resume("next");
    let exiting = client.frames();
    assert_eq!(position(&exiting[0]), position(&child[0]));
    assert_eq!(
        exiting[0].get("presentationHint").and_then(Json::as_str),
        Some("subtle")
    );
    assert!(
        exiting[0]
            .get("name")
            .unwrap()
            .as_str()
            .unwrap()
            .starts_with("Exit: ")
    );
    client.resume("stepOut");
    let parent = client.frames();
    assert_eq!(parent.len() + 1, exiting.len());
    assert_eq!(position(&parent[0]), position(frame));
    assert!(
        parent[0]
            .get("name")
            .unwrap()
            .as_str()
            .unwrap()
            .starts_with("Exit: ")
    );
    // The run prints on a thread of its own, which may come to it after the search has halted.
    while !client.output.contains("Computing initial states") {
        let message = client.read();
        client.events.push(message);
    }
    client.request("disconnect", Json::object([]));
    check.finish(0, "3 distinct states found");
}

#[test]
fn simulation_halts_at_an_invariant_and_preserves_the_verdict() {
    let (mut check, mut client) = Check::start(
        "M.tla",
        "Violation.cfg",
        &["-seed", "4", "-simulate", "num=1"],
    );
    let stop = client.resume("continue");
    assert_eq!(
        stop.get("reason").and_then(Json::as_str),
        Some("exception"),
        "{stop:?}"
    );
    assert_eq!(
        stop.get("text").and_then(Json::as_str),
        Some("Invariant Inv is violated.")
    );
    let frames = client.frames();
    assert_eq!(position(&frames[0]), [6, 18, 28]);
    for (expression, expected) in [("x", "0"), ("x'", "1")] {
        let value = client.evaluate(&frames[0], "watch", expression);
        assert_eq!(value.get("result").and_then(Json::as_str), Some(expected));
    }
    client.request("disconnect", Json::object([]));
    check.finish(12, "Invariant Inv is violated");
}

#[test]
fn evaluation_exception_stops_on_the_failing_subexpression() {
    let (mut check, mut client) = Check::start("Error.tla", "Error.cfg", &[]);
    let stop = client.resume("continue");
    assert_eq!(
        stop.get("reason").and_then(Json::as_str),
        Some("exception"),
        "{stop:?}"
    );
    assert_eq!(
        stop.get("text").and_then(Json::as_str),
        Some(r"The second argument of \div is 0.")
    );
    let frames = client.frames();
    assert_eq!(position(&frames[0]), [6, 8, 22]);
    assert!(frames.len() > 1);
    let watch = client.evaluate(&frames[0], "watch", "x");
    assert_eq!(watch.get("result").and_then(Json::as_str), Some("1"));
    client.request("disconnect", Json::object([]));
    check.finish(76, r"The second argument of \div is 0.");
}

#[test]
fn nosuspend_announces_the_listener_and_completes_without_a_client() {
    let dir = std::env::temp_dir().join(format!("tla-next-dap-nosuspend-{}", std::process::id()));
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/debugger");
    fs::create_dir_all(&dir).unwrap();
    for file in ["M.tla", "M.cfg"] {
        fs::copy(fixtures.join(file), dir.join(file)).unwrap();
    }
    let run = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args([
            "-debugger",
            "port=0,nosuspend,nohalt",
            "-deadlock",
            "-noGenerateSpecTE",
            "M.tla",
        ])
        .env_remove("TLA_NEXT_DEBUGGER")
        .current_dir(&dir)
        .output()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    let output = String::from_utf8(run.stdout).unwrap();
    assert_eq!(run.status.code(), Some(0), "{output}");
    let startup = output.find("Starting...").unwrap();
    let mut announcements = output.match_indices("Debugger is listening on 0.0.0.0/0.0.0.0:");
    let (at, _) = announcements.next().expect("debugger listener");
    assert!(at > startup);
    assert!(announcements.next().is_none());
    assert!(
        output.contains("3 states generated, 3 distinct states found"),
        "{output}"
    );
}

#[test]
fn terminate_stops_exploration_after_initialization() {
    let (mut check, mut client) = Check::start("M.tla", "M.cfg", &[]);
    client.request("terminate", Json::object([]));
    client.event("terminated");
    check.finish(
        0,
        "1 states generated, 1 distinct states found, 1 states left on queue.",
    );
}

#[test]
fn filters_generated_successors_and_unsatisfied_guards() {
    let (mut check, mut client) = Check::start("Guard.tla", "Guard.cfg", &[]);
    client.exception_filter("SpecBreakpointsFilter", "x' = 1");
    client.resume("continue");
    let frames = client.frames();
    let scopes = client.scopes(&frames[0]);
    for (name, value) in [("Successors", "1"), ("Trace", "0")] {
        let states = client.variables(named(&scopes, name));
        assert_value(named(&client.variables(&states[0]), "x"), value);
    }
    client.exception_filter("UnsatisfiedBreakpointsFilter", "x' = 2");
    client.resume("continue");
    let frames = client.frames();
    assert_eq!(position(&frames[0]), [6, 12, 18]);
    let result = client.evaluate(&frames[0], "watch", "x' = x + 1");
    assert_eq!(result.get("result").and_then(Json::as_str), Some("TRUE"));
    client.request("disconnect", Json::object([]));
    check.finish(0, "2 distinct states found");
}

#[test]
fn breakpoint_hit_condition_uses_the_state_level() {
    let (mut check, mut client) = Check::start("M.tla", "M.cfg", &[]);
    let set = client.breakpoints(
        "M.tla",
        vec![Json::object([
            ("line", Json::int(8)),
            ("hitCondition", Json::str("3")),
        ])],
    );
    assert_eq!(
        set.get("breakpoints").unwrap().as_array()[0].get("verified"),
        Some(&Json::Bool(true))
    );
    client.resume("continue");
    let frames = client.frames();
    assert_eq!(position(&frames[0]), [8, 5, 14]);
    let v = client.evaluate(&frames[0], "watch", "v");
    assert_eq!(v.get("result").and_then(Json::as_str), Some("2"));
    client.request("disconnect", Json::object([]));
    check.finish(0, "3 distinct states found");
}

#[test]
fn simulation_stepping_selects_the_nearest_farthest_and_previous_states() {
    let (mut check, mut client) = Check::start(
        "Choose.tla",
        "Choose.cfg",
        &["-simulate", "num=1", "-seed", "4", "-depth", "6"],
    );
    client.exception_filter("SpecBreakpointsFilter", "TRUE");
    client.resume("continue");
    let frames = client.frames();
    let scopes = client.scopes(&frames[0]);
    let initials = client.variables(named(&scopes, "Initials"));
    assert_eq!(initials.len(), 1);
    for (command, x, y) in [
        ("continue", "0", "0"),
        ("stepIn", "1", "0"),
        ("next", "2", "1"),
        ("stepOut", "1", "0"),
    ] {
        client.resume(command);
        let frames = client.frames();
        let scopes = client.scopes(&frames[0]);
        let successors = client.variables(named(&scopes, "Successors"));
        assert_eq!(successors.len(), 2);
        let trace = client.variables(named(&scopes, "Trace"));
        let selected = client.variables(&trace[0]);
        assert_value(named(&selected, "x"), x);
        assert_value(named(&selected, "y"), y);
    }
    client.request("disconnect", Json::object([]));
    check.finish(0, "Finished in");
}

#[test]
fn evaluates_a_let_operator_visible_in_the_selected_frame() {
    let (mut check, mut client) = Check::start("Local.tla", "Local.cfg", &[]);
    let initial = client.frames();
    let outside = client.evaluate(&initial[0], "watch", "Bump(7)");
    assert_eq!(
        outside.get("result").and_then(Json::as_str),
        Some(concat!(
            r"line 4, col 9 to line 4, col 13 of module Local\n\n",
            r#"Semantic error while parsing breakpoint expression \"Bump(7)\""#,
        ))
    );
    client.breakpoints("Local.tla", vec![Json::object([("line", Json::int(8))])]);
    client.resume("continue");
    let frames = client.frames();
    assert_eq!(position(&frames[0])[0], 8);
    let value = client.evaluate(&frames[0], "watch", "Bump(7)");
    assert_eq!(value.get("result").and_then(Json::as_str), Some("7"));
    client.request("disconnect", Json::object([]));
    check.finish(0, "1 distinct states found");
}

#[test]
fn inspects_compound_operator_arguments() {
    let (mut check, mut client) = Check::start("Compound.tla", "Compound.cfg", &[]);
    client.breakpoints(
        "Compound.tla",
        vec![Json::object([
            ("line", Json::int(7)),
            ("condition", Json::str("p[2] = 2")),
        ])],
    );
    client.resume("continue");
    let frames = client.frames();
    assert_eq!(position(&frames[0])[0], 7);
    let scopes = client.scopes(&frames[0]);
    let context = client.variables(named(&scopes, "Context"));
    assert_value(named(&context, "p"), "<<1, 2>>");
    let watched = client.evaluate(&frames[0], "watch", "p");
    assert_eq!(
        watched.get("result").and_then(Json::as_str),
        Some("<<1, 2>>")
    );
    client.request("disconnect", Json::object([]));
    check.finish(0, "1 distinct states found");
}

fn top(client: &mut Client) -> ([i64; 3], usize) {
    let frames = client.frames();
    (position(&frames[0]), frames.len())
}

#[test]
fn reverses_the_evaluation_of_an_action() {
    let (mut check, mut client) = Check::start("M.tla", "M.cfg", &[]);
    let refused = client.refused("stepBack", Json::object([("threadId", Json::int(0))]));
    assert_eq!(
        refused,
        "tla-next: not native yet: reversing outside a next-state action or a checked predicate"
    );
    client.breakpoints(
        "M.tla",
        vec![Json::object([
            ("line", Json::int(6)),
            ("column", Json::int(18)),
        ])],
    );
    client.resume("continue");
    assert_eq!(top(&mut client), ([6, 18, 28], 5));
    for (command, position, depth) in [
        ("stepIn", [6, 23, 28], 6),
        ("stepBack", [6, 18, 28], 5),
        ("stepBack", [6, 9, 14], 4),
        ("stepBack", [6, 9, 28], 3),
        ("reverseContinue", [6, 9, 28], 3),
        ("stepIn", [6, 9, 14], 4),
        ("continue", [6, 18, 28], 5),
    ] {
        client.resume(command);
        assert_eq!(top(&mut client), (position, depth), "{command}");
    }
    let frames = client.frames();
    let x = client.evaluate(&frames[0], "watch", "x");
    assert_eq!(x.get("result").and_then(Json::as_str), Some("0"));
    client.breakpoints("M.tla", Vec::new());
    client.request("disconnect", Json::object([]));
    check.finish(0, "3 distinct states found");
}

#[test]
fn simulation_goes_to_a_selected_state() {
    let (mut check, mut client) = Check::start(
        "Choose.tla",
        "Choose.cfg",
        &["-simulate", "num=1", "-seed", "4", "-depth", "6"],
    );
    client.exception_filter("SpecBreakpointsFilter", "TRUE");
    client.resume("continue");
    for (scope, index, trace) in [
        ("Initials", 0, vec![("0", "0")]),
        ("Successors", 1, vec![("1", "1"), ("0", "0")]),
        ("Successors", 0, vec![("2", "1"), ("1", "1"), ("0", "0")]),
        ("Trace", 1, vec![("1", "1"), ("0", "0")]),
        ("Trace", 0, vec![("1", "1"), ("0", "0")]),
    ] {
        let frames = client.frames();
        let scopes = client.scopes(&frames[0]);
        let states = client.variables(named(&scopes, scope));
        client.goto_state(&states[index]);
        let frames = client.frames();
        let scopes = client.scopes(&frames[0]);
        let states = client.variables(named(&scopes, "Trace"));
        let values: Vec<_> = states
            .iter()
            .map(|state| {
                let state = client.variables(state);
                ["x", "y"].map(|name| {
                    named(&state, name)
                        .get("value")
                        .and_then(Json::as_str)
                        .unwrap()
                        .to_string()
                })
            })
            .collect();
        let expected: Vec<_> = trace
            .iter()
            .map(|(x, y)| [x.to_string(), y.to_string()])
            .collect();
        assert_eq!(values, expected, "{scope} {index}");
    }
    client.request("disconnect", Json::object([]));
    check.finish(0, "Finished in");
}

#[test]
fn model_checking_declines_to_go_to_a_generated_state() {
    let (mut check, mut client) = Check::start("Guard.tla", "Guard.cfg", &[]);
    client.exception_filter("SpecBreakpointsFilter", "TRUE");
    client.resume("continue");
    let frames = client.frames();
    let scopes = client.scopes(&frames[0]);
    let initials = client.variables(named(&scopes, "Initials"));
    let reference = initials[0].get("variablesReference").unwrap().clone();
    let refused = client.refused(
        "tlaplus/gotoState",
        Json::object([("variablesReference", reference)]),
    );
    assert_eq!(
        refused,
        "tla-next: not native yet: selecting a state outside a simulation"
    );
    client.request("disconnect", Json::object([]));
    check.finish(0, "2 distinct states found");
}

#[test]
fn evaluates_debug_console_input_in_the_selected_frame() {
    let (mut check, mut client) = Check::start("M.tla", "M.cfg", &[]);
    client.breakpoints(
        "M.tla",
        vec![Json::object([
            ("line", Json::int(6)),
            ("column", Json::int(18)),
        ])],
    );
    client.resume("continue");
    let frames = client.frames();
    for (input, result) in [
        ("x + 1", "1"),
        (r"{1, 2} \cup {Limit}", "{1, 2, 5}"),
        (
            "1 +",
            r#"Syntax error while parsing breakpoint expression \"1 +\""#,
        ),
    ] {
        let value = client.evaluate(&frames[0], "repl", input);
        assert_eq!(value.get("result").and_then(Json::as_str), Some(result));
    }
    client.request("disconnect", Json::object([]));
    check.finish(0, "3 distinct states found");
}

#[test]
fn reverses_the_evaluation_of_an_invariant() {
    let (mut check, mut client) = Check::start("M.tla", "M.cfg", &[]);
    client.breakpoints("M.tla", vec![Json::object([("line", Json::int(8))])]);
    client.resume("continue");
    for (command, position) in [
        ("stepIn", [8, 5, 6]),
        ("stepBack", [8, 5, 14]),
        ("stepBack", [9, 8, 17]),
        ("reverseContinue", [9, 8, 17]),
        ("stepIn", [8, 5, 14]),
    ] {
        client.resume(command);
        assert_eq!(top(&mut client).0, position, "{command}");
    }
    client.breakpoints("M.tla", Vec::new());
    client.request("disconnect", Json::object([]));
    check.finish(0, "3 distinct states found");
}

// Each of the 61 frames builds 16,384 sets for its argument, which don't pile up as they are shown.
#[cfg(target_os = "linux")]
#[test]
fn shows_a_deep_stack_in_bounded_memory() {
    let (check, mut client) = Check::start("Deep.tla", "Deep.cfg", &[]);
    client.breakpoints("Deep.tla", vec![Json::object([("line", Json::int(7))])]);
    client.resume("continue");
    assert!(client.frames().len() > 61);
    let status = fs::read_to_string(format!("/proc/{}/status", check.child.id())).unwrap();
    let peak = status
        .lines()
        .find_map(|line| line.strip_prefix("VmHWM:")?.split_whitespace().next())
        .and_then(|kilobytes| kilobytes.parse::<u64>().ok())
        .expect("the peak memory");
    assert!(peak < 100_000, "{peak} kB");
}

// Building z' marks the value of y' as a function's after the frame of z' was entered with a
// tuple.
#[test]
fn shows_a_frame_as_it_was_entered() {
    for args in [
        &[][..],
        &["-simulate", "num=1", "-depth", "3", "-workers", "2"],
    ] {
        let (_check, mut client) = Check::start("Marks.tla", "Marks.cfg", args);
        client.breakpoints("Marks.tla", vec![Json::object([("line", Json::int(5))])]);
        client.resume("continue");
        let frames = client.frames();
        let entered = frames.iter().rfind(|frame| position(frame)[0] == 10);
        let scopes = client.scopes(entered.expect("the frame of z'"));
        let action = &client.variables(named(&scopes, "Action"))[0];
        let variables = client.variables(action);
        let y = named(&variables, "y'");
        assert_value(y, "<<5000, 6000>>");
        assert_eq!(
            y.get("type").and_then(Json::as_str),
            Some("TupleValue: a tuple"),
            "{args:?}"
        );
    }
    // a, a function until it is normalized, is the tuple q holds, and marks it so in the copy of
    // the store that the frames share.
    let (_check, mut client) = Check::start("Built.tla", "Built.cfg", &[]);
    client.breakpoints("Built.tla", vec![Json::object([("line", Json::int(5))])]);
    client.resume("continue");
    let frames = client.frames();
    let scopes = client.scopes(&frames[0]);
    let action = &client.variables(named(&scopes, "Action"))[0];
    let variables = client.variables(action);
    let q = named(&variables, "q ");
    assert_value(q, "<<5, 6>>");
    assert_eq!(
        q.get("type").and_then(Json::as_str),
        Some("TupleValue: a tuple")
    );
    // TLCModelValue ranks the string of s, which no longer sorts among the texts of a, and
    // ToString doesn't give a text the engine made for a.
    for (spec, a) in [("Ranked", r#"{"zz", "p1"}"#), ("Made", r#"{"zz", "71"}"#)] {
        let module = format!("{spec}.tla");
        let (_check, mut client) = Check::start(&module, &format!("{spec}.cfg"), &[]);
        client.breakpoints(&module, vec![Json::object([("line", Json::int(6))])]);
        client.resume("continue");
        let frames = client.frames();
        let body = frames.iter().rfind(|frame| position(frame)[0] == 5);
        let scopes = client.scopes(body.expect("the frame of G's body"));
        let context = client.variables(named(&scopes, "Context"));
        assert_value(named(&context, "a"), a);
    }
}
