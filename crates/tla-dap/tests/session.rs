//! A front end attaches over TCP, sets breakpoints, and inspects the state where the checking
//! thread halts.

use std::collections::HashMap;
use std::io::{BufReader, Write};
use std::net::TcpStream;
use std::sync::{Arc, mpsc};
use std::thread;

use tla_dap::json::Json;
use tla_dap::{
    Content, Debugger, Draft, Evaluator, Frame, Location, Module, Options, Renderer, Scope,
    Variable, server, wire,
};

struct Client {
    reader: BufReader<TcpStream>,
    writer: TcpStream,
    seq: i64,
}

impl Client {
    fn request(&mut self, command: &str, arguments: Json) -> Json {
        self.seq += 1;
        let mut message = Json::object([
            ("seq", Json::int(self.seq)),
            ("type", Json::str("request")),
            ("command", Json::str(command)),
        ]);
        if arguments != Json::Null {
            message.push("arguments", arguments);
        }
        wire::write_message(&mut self.writer, &message).unwrap();
        let seq = self.seq;
        self.until(|m| m.get("request_seq").and_then(Json::as_i64) == Some(seq))
    }

    fn until(&mut self, done: impl Fn(&Json) -> bool) -> Json {
        loop {
            let message = wire::read_message(&mut self.reader)
                .unwrap()
                .expect("a message");
            if done(&message) {
                return message;
            }
        }
    }

    fn event(&mut self, name: &str) -> Json {
        self.until(|m| m.get("event").and_then(Json::as_str) == Some(name))
    }
}

/// A writer that hands what is written to the test.
struct Lines(mpsc::Sender<String>);

impl Write for Lines {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let _ = self.0.send(String::from_utf8_lossy(bytes).into_owned());
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Drafts each frame as the frame itself.
struct Frames;

impl Renderer for Frames {
    fn frame(&self, draft: &Draft) -> (Frame, Evaluator) {
        let frame: &Frame = draft.downcast_ref().expect("a frame");
        (frame.clone(), self.evaluator(draft))
    }

    fn evaluator(&self, _draft: &Draft) -> Evaluator {
        Arc::new(|_| None)
    }

    fn history(&self, _draft: &Draft) -> Vec<(Frame, Evaluator)> {
        Vec::new()
    }
}

fn enter(debugger: &Debugger, frame: Frame, level: Option<usize>) {
    let location = Arc::new(frame.location.clone());
    let content = Content::Drafted(Box::new(frame), None);
    debugger.enter_frame(location, level, content, &Frames);
}

fn at(line: u32, begin: u32, end: u32) -> Location {
    Location {
        module: "M".to_owned(),
        begin_line: line,
        begin_column: begin,
        end_line: line,
        end_column: end,
    }
}

fn frame(name: &str, location: Location, x: &str) -> Frame {
    Frame {
        name: name.to_owned(),
        location,
        path: "/specs/M.tla".to_owned(),
        scopes: vec![Scope {
            name: "Context".to_owned(),
            presentation_hint: None,
            variables: vec![
                Variable {
                    name: "x".to_owned(),
                    value: x.to_owned(),
                    type_name: "IntValue: a TLA+ integer".to_owned(),
                    children: Vec::new(),
                },
                Variable {
                    name: "s".to_owned(),
                    value: "{1, 2}".to_owned(),
                    type_name: "SetEnumValue".to_owned(),
                    children: vec![
                        Variable {
                            name: "1".to_owned(),
                            value: "1".to_owned(),
                            type_name: "IntValue".to_owned(),
                            children: Vec::new(),
                        },
                        Variable {
                            name: "2".to_owned(),
                            value: "2".to_owned(),
                            type_name: "IntValue".to_owned(),
                            children: Vec::new(),
                        },
                    ],
                },
            ],
        }],
        exception: None,
    }
}

fn breakpoint_lines(response: &Json) -> Vec<(i64, bool)> {
    response
        .get("body")
        .and_then(|b| b.get("breakpoints"))
        .map(Json::as_array)
        .unwrap_or_default()
        .iter()
        .map(|b| {
            (
                b.get("line").and_then(Json::as_i64).unwrap(),
                b.get("verified") == Some(&Json::Bool(true)),
            )
        })
        .collect()
}

#[test]
fn halts_at_a_breakpoint_and_shows_the_state() {
    let modules = HashMap::from([(
        "M".to_owned(),
        Module {
            one_line_expressions: vec![4, 5, 6],
        },
    )]);
    let debugger = Debugger::new(
        Options {
            suspend: false,
            ..Options::default()
        },
        modules,
    );
    let listener = server::bind(0).unwrap();
    let port = listener.local_addr().unwrap().port();
    let (lines, printed) = mpsc::channel();
    let _server = server::serve(listener, debugger.clone(), Lines(lines));
    assert_eq!(
        printed.recv().unwrap(),
        format!("Debugger is listening on 0.0.0.0/0.0.0.0:{port}\n")
    );
    debugger.print("Starting...\n");

    let stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
    let mut client = Client {
        reader: BufReader::new(stream.try_clone().unwrap()),
        writer: stream,
        seq: 0,
    };

    let initialize = client.request(
        "initialize",
        Json::object([("adapterID", Json::str("tlaplus"))]),
    );
    let body = initialize.get("body").unwrap();
    assert_eq!(body.get("supportsStepBack"), Some(&Json::Bool(true)));
    assert_eq!(body.get("supportsGotoState"), Some(&Json::Bool(false)));
    let filters: Vec<&str> = body
        .get("exceptionBreakpointFilters")
        .map(Json::as_array)
        .unwrap_or_default()
        .iter()
        .filter_map(|f| f.get("filter").and_then(Json::as_str))
        .collect();
    assert_eq!(
        filters,
        [
            "ExceptionBreakpointsFilter",
            "UnsatisfiedBreakpointsFilter",
            "SpecBreakpointsFilter"
        ]
    );

    client.request("launch", Json::object([]));
    client.event("initialized");
    let output = client.event("output");
    assert_eq!(
        output
            .get("body")
            .and_then(|b| b.get("output"))
            .and_then(Json::as_str),
        Some("Starting...\n")
    );
    let stopped = client.event("stopped");
    assert_eq!(
        stopped
            .get("body")
            .and_then(|b| b.get("reason"))
            .and_then(Json::as_str),
        Some("")
    );

    let set = client.request(
        "setBreakpoints",
        Json::object([
            (
                "source",
                Json::object([
                    ("name", Json::str("M.tla")),
                    ("path", Json::str("/specs/M.tla")),
                ]),
            ),
            (
                "breakpoints",
                Json::Array(vec![
                    Json::object([("line", Json::int(5))]),
                    Json::object([("line", Json::int(1))]),
                ]),
            ),
        ]),
    );
    assert_eq!(breakpoint_lines(&set), [(5, true), (1, false)]);
    client.request("configurationDone", Json::Null);

    let threads = client.request("threads", Json::Null);
    assert_eq!(
        threads.get("body").unwrap().to_text(),
        r#"{"threads":[{"id":0,"name":"worker"}]}"#
    );
    let idle = client.request("stackTrace", Json::object([("threadId", Json::int(0))]));
    assert_eq!(
        idle.get("body").unwrap().to_text(),
        r#"{"stackFrames":[],"totalFrames":0}"#
    );

    // The checking thread: Init on line 4 holds no breakpoint, Next on line 5 does.
    let checker = debugger.clone();
    let (done, finished) = mpsc::channel();
    thread::spawn(move || {
        enter(&checker, frame("Init", at(4, 1, 12), "0"), None);
        checker.leave_frame(&Frames);
        enter(&checker, frame("Next", at(5, 1, 26), "1"), None);
        enter(&checker, frame("x' = x + 1", at(5, 16, 26), "1"), None);
        checker.leave_frame(&Frames);
        checker.leave_frame(&Frames);
        done.send(()).unwrap();
    });
    let stopped = client.event("stopped");
    assert_eq!(
        stopped.get("body").unwrap().to_text(),
        r#"{"reason":"","threadId":0}"#
    );

    let trace = client.request("stackTrace", Json::object([("threadId", Json::int(0))]));
    let frames = trace
        .get("body")
        .and_then(|b| b.get("stackFrames"))
        .map(Json::as_array)
        .unwrap();
    assert_eq!(frames.len(), 1);
    assert_eq!(frames[0].get("name").and_then(Json::as_str), Some("Next"));
    assert_eq!(frames[0].get("line").and_then(Json::as_i64), Some(5));
    assert_eq!(frames[0].get("endColumn").and_then(Json::as_i64), Some(27));
    let frame_id = frames[0].get("id").cloned().unwrap();

    let scopes = client.request("scopes", Json::object([("frameId", frame_id)]));
    let scope = &scopes
        .get("body")
        .and_then(|b| b.get("scopes"))
        .map(Json::as_array)
        .unwrap()[0];
    assert_eq!(scope.get("name").and_then(Json::as_str), Some("Context"));
    let reference = scope.get("variablesReference").cloned().unwrap();
    let variables = client.request(
        "variables",
        Json::object([("variablesReference", reference)]),
    );
    let variables = variables
        .get("body")
        .and_then(|b| b.get("variables"))
        .map(Json::as_array)
        .unwrap();
    assert_eq!(variables[0].get("value").and_then(Json::as_str), Some("1"));
    assert_eq!(
        variables[0]
            .get("variablesReference")
            .and_then(Json::as_i64),
        Some(0)
    );
    let nested = variables[1].get("variablesReference").cloned().unwrap();
    assert_ne!(nested, Json::int(0));
    let elements = client.request("variables", Json::object([("variablesReference", nested)]));
    let elements = elements
        .get("body")
        .and_then(|b| b.get("variables"))
        .map(Json::as_array)
        .unwrap();
    let names: Vec<&str> = elements
        .iter()
        .filter_map(|v| v.get("name").and_then(Json::as_str))
        .collect();
    assert_eq!(names, ["1", "2"]);

    // The nested expression on the same line doesn't halt again: one halt per breakpoint.
    client.request("continue", Json::object([("threadId", Json::int(0))]));
    finished.recv().unwrap();
    client.request("disconnect", Json::object([]));
}

#[test]
fn steps_into_each_frame_while_suspended() {
    let debugger = Debugger::new(Options::default(), HashMap::new());
    let listener = server::bind(0).unwrap();
    let port = listener.local_addr().unwrap().port();
    let (lines, printed) = mpsc::channel();
    let _server = server::serve(listener, debugger.clone(), Lines(lines));
    printed.recv().unwrap();

    // The checking thread halts on its first frame before any front end is there.
    let checker = debugger.clone();
    let (done, finished) = mpsc::channel();
    thread::spawn(move || {
        enter(&checker, frame("Init", at(4, 1, 12), "0"), None);
        enter(&checker, frame("x = 0", at(4, 9, 12), "0"), None);
        checker.leave_frame(&Frames);
        checker.leave_frame(&Frames);
        done.send(()).unwrap();
    });

    let stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
    let mut client = Client {
        reader: BufReader::new(stream.try_clone().unwrap()),
        writer: stream,
        seq: 0,
    };
    client.request("initialize", Json::object([]));
    client.request("launch", Json::object([]));
    client.event("stopped");
    let trace = client.request("stackTrace", Json::object([("threadId", Json::int(0))]));
    assert_eq!(
        trace
            .get("body")
            .and_then(|b| b.get("totalFrames"))
            .and_then(Json::as_i64),
        Some(1)
    );

    client.request("stepIn", Json::object([("threadId", Json::int(0))]));
    client.event("stopped");
    let trace = client.request("stackTrace", Json::object([("threadId", Json::int(0))]));
    let frames = trace
        .get("body")
        .and_then(|b| b.get("stackFrames"))
        .map(Json::as_array)
        .unwrap();
    let names: Vec<&str> = frames
        .iter()
        .filter_map(|f| f.get("name").and_then(Json::as_str))
        .collect();
    assert_eq!(names, ["x = 0", "Init"]);

    client.request("disconnect", Json::object([]));
    finished.recv().unwrap();
}

#[test]
fn pauses_at_the_next_frame_and_forgets_a_halt_once_resumed() {
    let options = Options {
        suspend: false,
        ..Options::default()
    };
    let debugger = Debugger::new(options, HashMap::new());
    let listener = server::bind(0).unwrap();
    let port = listener.local_addr().unwrap().port();
    let (lines, printed) = mpsc::channel();
    let _server = server::serve(listener, debugger.clone(), Lines(lines));
    printed.recv().unwrap();

    // The checking thread runs on without halting until the front end pauses it.
    let checker = debugger.clone();
    let (go, start) = mpsc::channel::<()>();
    let (popped, after_pop) = mpsc::channel::<()>();
    let (done, finished) = mpsc::channel();
    thread::spawn(move || {
        start.recv().unwrap();
        enter(&checker, frame("Init", at(4, 1, 12), "0"), None);
        checker.leave_frame(&Frames);
        popped.send(()).unwrap();
        done.send(()).unwrap();
    });

    let stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
    let mut client = Client {
        reader: BufReader::new(stream.try_clone().unwrap()),
        writer: stream,
        seq: 0,
    };
    client.request("initialize", Json::object([]));
    client.request("launch", Json::object([]));
    client.request("pause", Json::object([("threadId", Json::int(0))]));
    go.send(()).unwrap();
    let stopped = client.event("stopped");
    assert_eq!(
        stopped
            .get("body")
            .and_then(|b| b.get("reason"))
            .and_then(Json::as_str),
        Some("pause")
    );
    let trace = client.request("stackTrace", Json::object([("threadId", Json::int(0))]));
    let id = trace
        .get("body")
        .and_then(|b| b.get("stackFrames"))
        .map(Json::as_array)
        .and_then(|frames| {
            frames
                .first()
                .and_then(|f| f.get("id"))
                .and_then(Json::as_i64)
        })
        .expect("the halted frame");

    client.request("continue", Json::object([("threadId", Json::int(0))]));
    after_pop.recv().unwrap();
    // The halt's frame is gone: its scopes are none, and the server still answers.
    let scopes = client.request("scopes", Json::object([("frameId", Json::int(id))]));
    assert_eq!(scopes.get("body").and_then(|b| b.get("scopes")), None);
    client.request("threads", Json::Null);

    client.request("disconnect", Json::object([]));
    finished.recv().unwrap();
}

#[test]
fn hit_conditions_filter_by_trace_level_and_column() {
    let debugger = Debugger::new(
        Options {
            suspend: false,
            ..Options::default()
        },
        HashMap::new(),
    );
    let listener = server::bind(0).unwrap();
    let address = ("127.0.0.1", listener.local_addr().unwrap().port());
    let server = server::serve(listener, debugger.clone(), std::io::sink());
    let stream = TcpStream::connect(address).unwrap();
    let mut client = Client {
        reader: BufReader::new(stream.try_clone().unwrap()),
        writer: stream,
        seq: 0,
    };
    client.request(
        "setBreakpoints",
        Json::object([
            ("source", Json::object([("name", Json::str("M.tla"))])),
            (
                "breakpoints",
                Json::Array(vec![Json::object([
                    ("line", Json::int(5)),
                    ("column", Json::int(8)),
                    ("hitCondition", Json::str("3")),
                ])]),
            ),
        ]),
    );
    let worker = thread::spawn(move || {
        for level in 1..=3 {
            enter(&debugger, frame("parent", at(5, 1, 26), ""), Some(level));
            enter(
                &debugger,
                frame("child", at(5, 10, 12), &level.to_string()),
                Some(level),
            );
            debugger.leave_frame(&Frames);
            debugger.leave_frame(&Frames);
        }
    });
    client.event("stopped");
    let trace = client.request("stackTrace", Json::Null);
    let frame = &trace
        .get("body")
        .unwrap()
        .get("stackFrames")
        .unwrap()
        .as_array()[0];
    assert_eq!(frame.get("name").and_then(Json::as_str), Some("child"));
    let scopes = client.request(
        "scopes",
        Json::object([("frameId", frame.get("id").unwrap().clone())]),
    );
    let scope = &scopes
        .get("body")
        .unwrap()
        .get("scopes")
        .unwrap()
        .as_array()[0];
    let variables = client.request(
        "variables",
        Json::object([(
            "variablesReference",
            scope.get("variablesReference").unwrap().clone(),
        )]),
    );
    let x = &variables
        .get("body")
        .unwrap()
        .get("variables")
        .unwrap()
        .as_array()[0];
    assert_eq!(x.get("value").and_then(Json::as_str), Some("3"));

    drop(server);
    worker.join().unwrap();
    assert!(wire::read_message(&mut client.reader).unwrap().is_none());
    assert!(TcpStream::connect(address).is_err());
}

#[test]
fn next_stops_on_recursive_reentry_before_the_original_frame_exits() {
    let debugger = Debugger::new(Options::default(), HashMap::new());
    let listener = server::bind(0).unwrap();
    let address = ("127.0.0.1", listener.local_addr().unwrap().port());
    let _server = server::serve(listener, debugger.clone(), std::io::sink());
    let stream = TcpStream::connect(address).unwrap();
    let mut client = Client {
        reader: BufReader::new(stream.try_clone().unwrap()),
        writer: stream,
        seq: 0,
    };
    client.request("threads", Json::Null);
    let worker = thread::spawn(move || {
        enter(&debugger, frame("F", at(6, 5, 33), "2"), None);
        enter(&debugger, frame("F(n - 1)", at(6, 26, 33), "2"), None);
        enter(&debugger, frame("F", at(6, 5, 33), "1"), None);
        debugger.leave_frame(&Frames);
        debugger.leave_frame(&Frames);
        debugger.leave_frame(&Frames);
    });
    client.event("stopped");
    client.request("next", Json::object([("threadId", Json::int(0))]));
    client.event("stopped");
    let trace = client.request("stackTrace", Json::Null);
    let frames = trace
        .get("body")
        .unwrap()
        .get("stackFrames")
        .unwrap()
        .as_array();
    let names: Vec<_> = frames
        .iter()
        .map(|f| f.get("name").unwrap().as_str().unwrap())
        .collect();
    assert_eq!(names, ["F", "F(n - 1)", "F"]);
    client.request("disconnect", Json::object([]));
    worker.join().unwrap();
}

#[test]
fn first_inspection_from_history_includes_recorded_and_computed_constants() {
    let debugger = Debugger::new(Options::default(), HashMap::new());
    let integer = |name: &str, value: &str| Variable {
        name: name.to_owned(),
        value: value.to_owned(),
        type_name: "IntValue: an integer".to_owned(),
        children: vec![],
    };
    debugger.set_constant_provider(move |known| {
        assert_eq!(known.len(), 1);
        assert_eq!(known[0].name, "Limit");
        vec![integer("C", "6")]
    });
    let listener = server::bind(0).unwrap();
    let port = listener.local_addr().unwrap().port();
    let (lines, printed) = mpsc::channel();
    let _server = server::serve(listener, debugger.clone(), Lines(lines));
    printed.recv().unwrap();
    let worker = thread::spawn(move || {
        debugger.set_history(vec![(
            frame("Initial state", at(4, 1, 12), "0"),
            Arc::new(|_| None),
        )]);
        let mut active = frame("Current state", at(6, 1, 12), "1");
        active.scopes.push(Scope {
            name: "Constants".into(),
            presentation_hint: Some("registers".into()),
            variables: vec![integer("Limit", "5")],
        });
        enter(&debugger, active, None);
        debugger.leave_frame(&Frames);
    });
    let stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
    let mut client = Client {
        reader: BufReader::new(stream.try_clone().unwrap()),
        writer: stream,
        seq: 0,
    };
    client.request("initialize", Json::object([]));
    client.request("launch", Json::object([]));
    client.event("stopped");
    let trace = client.request("stackTrace", Json::object([("threadId", Json::int(0))]));
    let frames = trace
        .get("body")
        .unwrap()
        .get("stackFrames")
        .unwrap()
        .as_array();
    assert_eq!(frames.len(), 2);
    for f in frames.iter().rev() {
        let result = client.request(
            "scopes",
            Json::object([("frameId", f.get("id").unwrap().clone())]),
        );
        let constants = result
            .get("body")
            .unwrap()
            .get("scopes")
            .unwrap()
            .as_array()
            .iter()
            .find(|scope| scope.get("name").and_then(Json::as_str) == Some("Constants"))
            .unwrap();
        let result = client.request(
            "variables",
            Json::object([(
                "variablesReference",
                constants.get("variablesReference").unwrap().clone(),
            )]),
        );
        let variables = result
            .get("body")
            .unwrap()
            .get("variables")
            .unwrap()
            .as_array();
        let values: Vec<_> = variables
            .iter()
            .map(|v| {
                (
                    v.get("name").and_then(Json::as_str).unwrap(),
                    v.get("value").and_then(Json::as_str).unwrap(),
                )
            })
            .collect();
        assert_eq!(values, [("C", "6"), ("Limit", "5")]);
    }
    client.request("disconnect", Json::object([]));
    worker.join().unwrap();
}

#[test]
fn serves_a_fragmented_request_and_stops_during_an_unfinished_one() {
    let debugger = Debugger::new(Options::default(), HashMap::new());
    let listener = server::bind(0).unwrap();
    let port = listener.local_addr().unwrap().port();
    let server = server::serve(listener, debugger, std::io::sink());
    let stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
    stream
        .set_read_timeout(Some(std::time::Duration::from_secs(10)))
        .unwrap();
    let mut client = Client {
        reader: BufReader::new(stream.try_clone().unwrap()),
        writer: stream,
        seq: 0,
    };
    let request = r#"{"seq":1,"type":"request","command":"threads"}"#;
    write!(
        client.writer,
        "Content-Length: {}\r\n\r\n{}",
        request.len(),
        &request[..8]
    )
    .unwrap();
    thread::sleep(std::time::Duration::from_millis(50));
    client.writer.write_all(&request.as_bytes()[8..]).unwrap();
    let response = client.until(|m| m.get("request_seq").and_then(Json::as_i64) == Some(1));
    assert_eq!(response.get("success"), Some(&Json::Bool(true)));
    client
        .writer
        .write_all(b"Content-Length: 100\r\n\r\n{")
        .unwrap();
    let (done, closed) = mpsc::channel();
    let stopping = thread::spawn(move || {
        drop(server);
        let _ = done.send(());
    });
    closed
        .recv_timeout(std::time::Duration::from_secs(10))
        .expect("the server should finish while the client still holds the incomplete request");
    stopping.join().unwrap();
    assert!(TcpStream::connect(("127.0.0.1", port)).is_err());
}
