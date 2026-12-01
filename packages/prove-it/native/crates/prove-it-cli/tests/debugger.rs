//! `-debugger` behind PROVE_IT_DEBUGGER=1: a front end attaches, halts at a breakpoint on
//! Next's line and reads the state there and the state before it.

use std::io::{BufRead, BufReader};
use std::net::TcpStream;
use std::path::Path;
use std::process::{Command, Stdio};

use tla_dap::json::Json;
use tla_dap::wire;

fn request(stream: &mut TcpStream, seq: i64, command: &str, arguments: Json) {
    let message = Json::object([
        ("seq", Json::int(seq)),
        ("type", Json::str("request")),
        ("command", Json::str(command)),
        ("arguments", arguments),
    ]);
    wire::write_message(stream, &message).unwrap();
}

fn until(reader: &mut BufReader<TcpStream>, done: impl Fn(&Json) -> bool) -> Json {
    loop {
        let message = wire::read_message(reader).unwrap().expect("a message");
        if done(&message) {
            return message;
        }
    }
}

fn response(reader: &mut BufReader<TcpStream>, seq: i64) -> Json {
    until(reader, |m| {
        m.get("request_seq").and_then(Json::as_i64) == Some(seq)
    })
}

fn body_list<'j>(message: &'j Json, key: &str) -> &'j [Json] {
    message
        .get("body")
        .and_then(|b| b.get(key))
        .map(Json::as_array)
        .unwrap_or_default()
}

#[test]
fn declines_without_the_gate() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/debugger");
    let output = Command::new(env!("CARGO_BIN_EXE_prove-it"))
        .args(["-debugger", "nosuspend", "M.tla"])
        .current_dir(&dir)
        .env_remove("PROVE_IT_DEBUGGER")
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout) + String::from_utf8_lossy(&output.stderr);
    assert!(
        text.contains("prove-it: not native yet: the TLC option -debugger"),
        "{text}"
    );
}

#[test]
fn halts_at_next_and_shows_the_states() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/debugger");
    let mut child = Command::new(env!("CARGO_BIN_EXE_prove-it"))
        .args(["-debugger", "port=0", "-noGenerateSpecTE", "M.tla"])
        .current_dir(&dir)
        .env("PROVE_IT_DEBUGGER", "1")
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let mut out = BufReader::new(child.stdout.take().unwrap());
    let port = loop {
        let mut line = String::new();
        assert_ne!(out.read_line(&mut line).unwrap(), 0, "no listening line");
        if let Some(rest) = line.strip_prefix("Debugger is listening on 0.0.0.0/0.0.0.0:") {
            break rest.trim().parse::<u16>().unwrap();
        }
    };
    let mut stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
    let mut reader = BufReader::new(stream.try_clone().unwrap());

    request(&mut stream, 1, "initialize", Json::object([]));
    response(&mut reader, 1);
    request(&mut stream, 2, "launch", Json::object([]));
    until(&mut reader, |m| {
        m.get("event").and_then(Json::as_str) == Some("stopped")
    });
    request(
        &mut stream,
        3,
        "setBreakpoints",
        Json::object([
            ("source", Json::object([("name", Json::str("M.tla"))])),
            (
                "breakpoints",
                Json::Array(vec![Json::object([("line", Json::int(5))])]),
            ),
        ]),
    );
    response(&mut reader, 3);
    request(
        &mut stream,
        4,
        "continue",
        Json::object([("threadId", Json::int(0))]),
    );
    // Launch and the initial halt can both send `stopped`. Only a halt after the
    // continue response belongs to the breakpoint.
    response(&mut reader, 4);
    until(&mut reader, |m| {
        m.get("event").and_then(Json::as_str) == Some("stopped")
    });

    request(
        &mut stream,
        5,
        "stackTrace",
        Json::object([("threadId", Json::int(0))]),
    );
    let trace = response(&mut reader, 5);
    let frame = &body_list(&trace, "stackFrames")[0];
    assert_eq!(frame.get("name").and_then(Json::as_str), Some("Next"));
    assert_eq!(frame.get("line").and_then(Json::as_i64), Some(5));
    let id = frame.get("id").cloned().unwrap();

    request(&mut stream, 6, "scopes", Json::object([("frameId", id)]));
    let scopes = response(&mut reader, 6);
    let mut seen = Vec::new();
    for (seq, scope) in (7..).zip(body_list(&scopes, "scopes")) {
        let reference = scope.get("variablesReference").cloned().unwrap();
        request(
            &mut stream,
            seq,
            "variables",
            Json::object([("variablesReference", reference)]),
        );
        let variables = response(&mut reader, seq);
        for variable in body_list(&variables, "variables") {
            seen.push(format!(
                "{} {}={}",
                scope.get("name").and_then(Json::as_str).unwrap(),
                variable.get("name").and_then(Json::as_str).unwrap(),
                variable.get("value").and_then(Json::as_str).unwrap(),
            ));
        }
    }
    assert_eq!(seen, ["Context x=1", "Trace x=0"]);

    request(&mut stream, 20, "disconnect", Json::object([]));
    response(&mut reader, 20);
    let mut rest = String::new();
    while out.read_line(&mut rest).unwrap() != 0 {}
    child.wait().unwrap();
    assert!(rest.contains("3 distinct states found"), "{rest}");
}
