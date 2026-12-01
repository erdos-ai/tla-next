//! `-loadTrace json <file>`: the trace `-dumpTrace json` wrote, which TLC's `_JsonTrace` reads
//! with `JsonDeserialize` and checks each state against (`_JsonTraceConstraint`), with a VIEW that
//! keeps apart the states of different levels (`_JsonTraceView`).
//!
//! The engine doesn't evaluate `JsonDeserialize`, so the binary reads the file itself and writes
//! the module's definitions with the values as literals: objects as records, arrays as tuples,
//! as `JsonDeserialize` builds them, and declines what it doesn't read the same.

/// A JSON value as the file holds it.
enum Json {
    Number(String),
    Text(String),
    Boolean(bool),
    Null,
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

struct Parser<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Parser<'_> {
    fn skip_space(&mut self) {
        while self
            .bytes
            .get(self.at)
            .is_some_and(|byte| matches!(byte, b' ' | b'\t' | b'\n' | b'\r'))
        {
            self.at += 1;
        }
    }

    fn eat(&mut self, byte: u8) -> Option<()> {
        self.skip_space();
        (self.bytes.get(self.at) == Some(&byte)).then(|| self.at += 1)
    }

    fn parse_text(&mut self) -> Option<String> {
        self.eat(b'"')?;
        let mut text = String::new();
        loop {
            let byte = *self.bytes.get(self.at)?;
            self.at += 1;
            match byte {
                b'"' => return Some(text),
                // Escapes beyond these are of text the binary declines.
                b'\\' => {
                    let escaped = *self.bytes.get(self.at)?;
                    self.at += 1;
                    text.push(match escaped {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        _ => return None,
                    });
                }
                0x20..=0x7e => text.push(byte as char),
                _ => return None,
            }
        }
    }

    fn parse(&mut self) -> Option<Json> {
        self.skip_space();
        match *self.bytes.get(self.at)? {
            b'"' => self.parse_text().map(Json::Text),
            b'[' => {
                self.at += 1;
                let mut items = Vec::new();
                if self.eat(b']').is_some() {
                    return Some(Json::Array(items));
                }
                loop {
                    items.push(self.parse()?);
                    if self.eat(b']').is_some() {
                        return Some(Json::Array(items));
                    }
                    self.eat(b',')?;
                }
            }
            b'{' => {
                self.at += 1;
                let mut fields = Vec::new();
                if self.eat(b'}').is_some() {
                    return Some(Json::Object(fields));
                }
                loop {
                    self.skip_space();
                    let key = self.parse_text()?;
                    // TLC's reader keeps the last of a repeated key, which the lookups here don't.
                    if fields.iter().any(|(name, _)| *name == key) {
                        return None;
                    }
                    self.eat(b':')?;
                    fields.push((key, self.parse()?));
                    if self.eat(b'}').is_some() {
                        return Some(Json::Object(fields));
                    }
                    self.eat(b',')?;
                }
            }
            _ => {
                for (word, value) in [
                    ("true", Json::Boolean(true)),
                    ("false", Json::Boolean(false)),
                    ("null", Json::Null),
                ] {
                    if self.bytes[self.at..].starts_with(word.as_bytes()) {
                        self.at += word.len();
                        return Some(value);
                    }
                }
                let start = self.at;
                while self.bytes.get(self.at).is_some_and(|byte| {
                    byte.is_ascii_digit() || matches!(byte, b'-' | b'+' | b'.' | b'e' | b'E')
                }) {
                    self.at += 1;
                }
                (self.at > start).then(|| {
                    Json::Number(String::from_utf8_lossy(&self.bytes[start..self.at]).into())
                })
            }
        }
    }
}

fn get<'a>(fields: &'a [(String, Json)], key: &str) -> Option<&'a Json> {
    fields
        .iter()
        .find_map(|(name, value)| (name == key).then_some(value))
}

fn is_identifier(text: &str) -> bool {
    text.bytes()
        .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        && text.bytes().any(|byte| byte.is_ascii_alphabetic())
}

/// The TLA+ literal of the value `JsonDeserialize` builds, where the binary writes one TLC reads
/// the same: integers TLC's ints hold, text without escapes beyond a quote and a backslash,
/// booleans, and tuples and records of them, a record's fields being identifiers.
fn is_deserialized(value: &Json) -> bool {
    match value {
        Json::Number(text) => text
            .parse::<i32>()
            .is_ok_and(|number| *text == number.to_string()),
        Json::Text(_) | Json::Boolean(_) => true,
        Json::Null => false,
        Json::Array(items) => items.iter().all(is_deserialized),
        Json::Object(fields) => fields.iter().all(|(_, value)| is_deserialized(value)),
    }
}

fn to_literal(value: &Json) -> Option<String> {
    Some(match value {
        Json::Number(text) => {
            let number: i32 = text.parse().ok()?;
            if text != &number.to_string() {
                return None;
            }
            text.clone()
        }
        Json::Text(text) => format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\"")),
        Json::Boolean(value) => (if *value { "TRUE" } else { "FALSE" }).into(),
        Json::Null => return None,
        Json::Array(items) => format!(
            "<<{}>>",
            items
                .iter()
                .map(to_literal)
                .collect::<Option<Vec<_>>>()?
                .join(", ")
        ),
        Json::Object(fields) => {
            if fields.is_empty()
                || fields.iter().any(|(name, _)| !is_identifier(name))
                || fields.iter().enumerate().any(|(index, (name, _))| {
                    fields[..index].iter().any(|(other, _)| other == name)
                })
            {
                return None;
            }
            format!(
                "[{}]",
                fields
                    .iter()
                    .map(|(name, value)| Some(format!("{name} |-> {}", to_literal(value)?)))
                    .collect::<Option<Vec<_>>>()?
                    .join(", ")
            )
        }
    })
}

/// The trace a JSON file holds, as `_JsonTrace` reads it.
pub struct LoadedTrace {
    /// `trace[i][2]`, each state's fields with their literals, by position.
    states: Vec<Vec<(String, String)>>,
    /// `vars`, in the order of TLC's set of strings.
    vars: Vec<String>,
    /// `_JsonTraceLassoTarget`.
    lasso_target: i64,
}

impl LoadedTrace {
    /// The trace, or none where the file isn't one `-dumpTrace json` writes of values the binary
    /// reads the same, or `_JsonTrace` would fail to read it.
    pub fn parse(text: &str) -> Option<LoadedTrace> {
        let mut parser = Parser {
            bytes: text.as_bytes(),
            at: 0,
        };
        let Json::Object(dump) = parser.parse()? else {
            return None;
        };
        parser.skip_space();
        if parser.at != parser.bytes.len() {
            return None;
        }
        // JsonDeserialize converts the whole document, its levels and the actions' locations
        // too, and fails on a number that isn't an int or on null.
        if !dump.iter().all(|(_, value)| is_deserialized(value)) {
            return None;
        }
        let Some(Json::Object(counter_example)) = get(&dump, "counterexample") else {
            return None;
        };
        let Some(Json::Array(vars)) = get(&dump, "vars") else {
            return None;
        };
        let mut vars = vars
            .iter()
            .map(|var| match var {
                Json::Text(name) if is_identifier(name) => Some(name.clone()),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        // `{vars[i] : i \in DOMAIN vars}`: TLC's strings compare as Java's Strings, which for
        // ASCII is the bytes' order.
        vars.sort();
        vars.dedup();
        let Some(Json::Array(states)) = get(counter_example, "state") else {
            return None;
        };
        let states = states
            .iter()
            .map(|pair| {
                let Json::Array(pair) = pair else {
                    return None;
                };
                let [Json::Number(_), Json::Object(state)] = pair.as_slice() else {
                    return None;
                };
                state
                    .iter()
                    .map(|(name, value)| Some((name.clone(), to_literal(value)?)))
                    .collect::<Option<Vec<_>>>()
            })
            .collect::<Option<Vec<_>>>()?;
        let Some(Json::Array(actions)) = get(counter_example, "action") else {
            return None;
        };
        let mut lasso_target = 0;
        for action in actions {
            let Json::Array(action) = action else {
                return None;
            };
            let level = |at: usize| match action.get(at) {
                Some(Json::Array(pair)) => match pair.first() {
                    Some(Json::Number(text)) => text.parse::<i32>().ok().map(i64::from),
                    _ => None,
                },
                _ => None,
            };
            let (source, target) = (level(0)?, level(2)?);
            if target <= source && lasso_target == 0 {
                lasso_target = target;
            }
        }
        Some(LoadedTrace {
            states,
            vars,
            lasso_target,
        })
    }

    /// The constraint and the VIEW, for a spec of these variables, appended to the root module,
    /// or none where TLC would fail to evaluate them: a state of the trace without a variable of
    /// both the trace and the spec, which `trace[level][2][v]` doesn't find.
    pub fn get_definitions(&self, variables: &[String]) -> Option<String> {
        if variables.is_empty() || variables.iter().any(|name| name.starts_with("__LoadTrace")) {
            return None;
        }
        let compared: Vec<&String> = self
            .vars
            .iter()
            .filter(|var| variables.contains(var))
            .collect();
        let mut levels = Vec::new();
        for (index, state) in self.states.iter().enumerate() {
            let conjuncts = compared
                .iter()
                .map(|var| get_field(state, var).map(|literal| format!("{var} = {literal}")))
                .collect::<Option<Vec<_>>>()?;
            let body = if conjuncts.is_empty() {
                "TRUE".to_owned()
            } else {
                conjuncts.join(" /\\ ")
            };
            levels.push(format!("(level = {} => ({body}))", index + 1));
        }
        let constraint = if levels.is_empty() {
            "TRUE".to_owned()
        } else {
            levels.join(" /\\ ")
        };
        let state = format!(
            "[{}]",
            variables
                .iter()
                .map(|name| format!("{name} |-> {name}"))
                .collect::<Vec<_>>()
                .join(", ")
        );
        Some(format!(
            "__LoadTraceConstraint == LET _T == INSTANCE TLC level == _T!TLCGet(\"level\") IN {constraint}\n\
             __LoadTraceView == LET _T == INSTANCE TLC _N == INSTANCE Naturals level == _T!TLCGet(\"level\") IN \
             IF _N!<=(level, {}) THEN << level, {state} >> ELSE << {}, {state} >>\n",
            self.states.len(),
            self.lasso_target,
        ))
    }
}

fn get_field<'a>(state: &'a [(String, String)], name: &str) -> Option<&'a str> {
    state
        .iter()
        .find_map(|(field, literal)| (field == name).then_some(literal.as_str()))
}

#[cfg(test)]
mod tests {
    use super::LoadedTrace;

    // What `-dumpTrace json t.json` of TLC d8fb231 wrote for an invariant violated at level 4.
    const DUMPED: &str = r#"{"counterexample":{"action":[[[1,{"x":0,"y":0}],{"name":"Next","location":{"beginLine":5,"beginColumn":12,"endLine":5,"endColumn":31,"module":"M"}},[2,{"x":1,"y":0}]],[[2,{"x":1,"y":0}],{"name":"Next","location":{"beginLine":5,"beginColumn":12,"endLine":5,"endColumn":31,"module":"M"}},[3,{"x":2,"y":0}]]],"state":[[1,{"x":0,"y":0}],[2,{"x":1,"y":0}],[3,{"x":2,"y":0}]]},"vars":["y","x"]}"#;

    #[test]
    fn writes_the_constraint_and_view() {
        let trace = LoadedTrace::parse(DUMPED).unwrap();
        assert_eq!(trace.vars, ["x", "y"]);
        assert_eq!(trace.lasso_target, 0);
        let text = trace.get_definitions(&["x".into(), "y".into()]).unwrap();
        assert!(text.contains(
            "(level = 1 => (x = 0 /\\ y = 0)) /\\ (level = 2 => (x = 1 /\\ y = 0)) /\\ (level = 3 => (x = 2 /\\ y = 0))"
        ));
        assert!(text.contains("IF _N!<=(level, 3) THEN << level, [x |-> x, y |-> y] >> ELSE << 0, [x |-> x, y |-> y] >>"));
        // Only the variables of both the trace and the spec are compared.
        let text = trace.get_definitions(&["x".into(), "z".into()]).unwrap();
        assert!(text.contains("(level = 1 => (x = 0))"));
    }

    #[test]
    fn finds_the_lasso_target() {
        let lasso = r#"{"counterexample":{"action":[[[1,{"x":0}],{},[2,{"x":1}]],[[2,{"x":1}],{},[1,{"x":0}]]],"state":[[1,{"x":0}],[2,{"x":1}]]},"vars":["x"]}"#;
        assert_eq!(LoadedTrace::parse(lasso).unwrap().lasso_target, 1);
    }

    #[test]
    fn declines_what_it_does_not_read_the_same() {
        for text in [
            "",
            "{}",
            r#"{"counterexample":{"action":[],"state":[[1,{"x":0.5}]]},"vars":["x"]}"#,
            r#"{"counterexample":{"action":[],"state":[[1,{"x":null}]]},"vars":["x"]}"#,
            r#"{"counterexample":{"action":[],"state":[[1,{"x":"a\nb"}]]},"vars":["x"]}"#,
            r#"{"counterexample":{"action":[],"state":[[1,{"x":{}}]]},"vars":["x"]}"#,
            r#"{"counterexample":{"action":[],"state":[[1,{"x":1}]]},"vars":["x"]} trailing"#,
            r#"{"counterexample":{"action":[],"state":[[1,{"x":1,"x":0}]]},"vars":["x"]}"#,
            r#"{"counterexample":{"action":[],"state":[[1.5,{"x":0}]]},"vars":["x"]}"#,
            r#"{"counterexample":{"action":[],"state":[[1,{"x":0}]]},"vars":["x"],"note":null}"#,
            r#"{"counterexample":{"action":[],"state":[[1,{"x":1}]]},"vars":["x"],"vars":["y"]}"#,
        ] {
            assert!(LoadedTrace::parse(text).is_none(), "{text}");
        }
        // A state without a variable the trace and the spec share fails TLC's lookup.
        let trace = LoadedTrace::parse(
            r#"{"counterexample":{"action":[],"state":[[1,{"x":1}]]},"vars":["x","y"]}"#,
        )
        .unwrap();
        assert!(trace.get_definitions(&["x".into(), "y".into()]).is_none());
    }
}
