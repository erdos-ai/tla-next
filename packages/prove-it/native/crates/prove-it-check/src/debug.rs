//! `-debugger`'s frames of the search: each state it finds, shown as TLC's debugger shows the
//! states Init and Next generate.

use std::collections::HashMap;
use std::net::TcpListener;

use tla_dap::{Debugger, Frame, Location, Options, Scope, Variable};
use tla_values::print::format_value;
use tla_values::{Id, Store};

/// A state's frame: its variables, in TLC's order of them, in the `Context` scope, and the
/// state it follows, where there is one, in `Trace`.
pub fn state_frame(
    name: &str,
    location: Location,
    path: &str,
    variables: &[&str],
    store: &Store,
    state: &[Id],
    previous: Option<&[Id]>,
) -> Frame {
    let render = |values: &[Id]| -> Vec<Variable> {
        variables
            .iter()
            .zip(values)
            .map(|(name, id)| Variable {
                name: (*name).to_owned(),
                value: format_value(store, *id).unwrap_or_else(|_| "?".to_owned()),
                type_name: String::new(),
                children: Vec::new(),
            })
            .collect()
    };
    let mut scopes = vec![Scope {
        name: "Context".to_owned(),
        presentation_hint: None,
        variables: render(state),
    }];
    if let Some(previous) = previous {
        scopes.push(Scope {
            name: "Trace".to_owned(),
            presentation_hint: None,
            variables: render(previous),
        });
    }
    Frame {
        name: name.to_owned(),
        location,
        path: path.to_owned(),
        scopes,
        exception: None,
    }
}

/// What the search's states are shown with: the debugger, where Init and Next are, the root
/// module's file and the variables' names in TLC's order.
pub struct Session {
    pub debugger: Debugger,
    pub init: Location,
    pub next: Location,
    pub path: String,
    pub variables: Vec<String>,
}

impl Session {
    /// Hands a state the search found to the debugger, which halts there where a breakpoint on
    /// Init's or Next's line or a step says to, and returns once the front end resumes.
    pub fn report(&self, store: &Store, state: &[Id], previous: Option<&[Id]>) {
        let (name, location) = match previous {
            None => ("Init", &self.init),
            Some(_) => ("Next", &self.next),
        };
        let names: Vec<&str> = self.variables.iter().map(String::as_str).collect();
        let frame = state_frame(
            name,
            location.clone(),
            &self.path,
            &names,
            store,
            state,
            previous,
        );
        self.debugger.push_frame(frame);
        self.debugger.pop_frame();
    }
}

/// `-debugger` ready to start: the session the search reports to and the socket it listens on.
pub struct Debugging {
    pub session: Session,
    pub listener: TcpListener,
}

/// Where Init's or Next's body is, as the front end gives it: name, module, and begin line and
/// column, end line and column.
type Place = (String, String, [i32; 4]);

fn get_location(place: &Place) -> Location {
    let [begin_line, begin_column, end_line, end_column] = place.2.map(|n| n.max(0) as u32);
    Location {
        module: place.1.clone(),
        begin_line,
        begin_column,
        end_line,
        end_column,
    }
}

/// What `-debugger`'s values ask for, or why the binary declines them: in a simulation, with
/// more than one worker, outside the file system, at a port no socket takes, or where the
/// front end can't place Init or Next.
pub fn prepare(
    values: &[String],
    spec_path: &str,
    variables: Vec<String>,
    places: (Option<&Place>, Option<&Place>),
    is_simulation: bool,
    workers: usize,
    is_file_system: bool,
) -> Result<Debugging, String> {
    if is_simulation {
        return Err("-debugger in a simulation".to_owned());
    }
    if workers != 1 {
        return Err("-debugger with more than one worker".to_owned());
    }
    if !is_file_system {
        return Err("-debugger outside the file system".to_owned());
    }
    let (port, suspend, halt) = match values.first() {
        Some(value) => tla_dap::parse_argument(value).unwrap_or((4712, true, true)),
        None => (tla_dap::server::DEFAULT_PORT.into(), true, true),
    };
    let port = u16::try_from(port).map_err(|_| format!("-debugger port={port}"))?;
    let (Some(init), Some(next)) = places else {
        return Err("-debugger where Init or NEXT has no place of its own".to_owned());
    };
    // The frames point the front end at the root module's file, which holds Init and Next only
    // where the root module defines them.
    let root = std::path::Path::new(spec_path)
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or_default();
    if init.1 != root || next.1 != root {
        return Err("-debugger where Init or NEXT is defined outside the root module".to_owned());
    }
    let listener = tla_dap::server::bind(port)
        .map_err(|error| format!("-debugger where port {port} is unavailable: {error}"))?;
    let path = std::path::absolute(spec_path)
        .map(|path| path.display().to_string())
        .unwrap_or_else(|_| spec_path.to_owned());
    let debugger = Debugger::new(
        Options {
            suspend,
            halt,
            workers,
            simulation: false,
        },
        HashMap::new(),
    );
    Ok(Debugging {
        session: Session {
            debugger,
            init: get_location(init),
            next: get_location(next),
            path,
            variables,
        },
        listener,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shows_a_successor_and_the_state_before_it() {
        let mut store = Store::new();
        let one = store.int(1).unwrap();
        let zero = store.int(0).unwrap();
        let location = Location {
            module: "M".to_owned(),
            begin_line: 5,
            begin_column: 1,
            end_line: 5,
            end_column: 26,
        };
        let frame = state_frame(
            "Next",
            location,
            "/M.tla",
            &["x"],
            &store,
            &[one],
            Some(&[zero]),
        );
        assert_eq!(frame.scopes.len(), 2);
        assert_eq!(frame.scopes[0].variables[0].name, "x");
        assert_eq!(frame.scopes[0].variables[0].value, "1");
        assert_eq!(frame.scopes[1].name, "Trace");
        assert_eq!(frame.scopes[1].variables[0].value, "0");
    }
}

#[cfg(test)]
mod session_tests {
    use super::*;
    use std::collections::HashMap;
    use tla_dap::Options;

    #[test]
    fn runs_on_without_a_front_end_or_a_suspend() {
        let at = |line| Location {
            module: "M".to_owned(),
            begin_line: line,
            begin_column: 1,
            end_line: line,
            end_column: 10,
        };
        let session = Session {
            debugger: Debugger::new(
                Options {
                    suspend: false,
                    ..Options::default()
                },
                HashMap::new(),
            ),
            init: at(4),
            next: at(5),
            path: "/M.tla".to_owned(),
            variables: vec!["x".to_owned()],
        };
        let mut store = Store::new();
        let zero = store.int(0).unwrap();
        let one = store.int(1).unwrap();
        session.report(&store, &[zero], None);
        session.report(&store, &[one], Some(&[zero]));
    }
}
