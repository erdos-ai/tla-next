//! TLC's `-debugger`: a Debug Adapter Protocol server the TLA+ extension of VS Code attaches
//! to, to halt the check at breakpoints and look at its state.

pub mod debugger;
pub mod json;
pub mod server;
pub mod wire;

pub use debugger::{
    Choice, Content, Debugger, Draft, Evaluator, Filter, Frame, Location, Module, Options,
    Renderer, Scope, Step, Variable,
};

/// `-debugger`'s argument, as `TLC.handleParameters` reads it: the port, which may be past
/// what a socket takes, and whether to wait for a front end before checking and to halt on
/// errors. `None` where the argument after
/// `-debugger` is none of its own, which TLC leaves for the next option.
pub fn parse_argument(argument: &str) -> Option<(u32, bool, bool)> {
    if !["port=", "nosuspend", "nohalt", "suspend", "halt"]
        .iter()
        .any(|word| argument.contains(word))
    {
        return None;
    }
    let lower = argument.to_lowercase();
    let suspend = !lower.contains("nosuspend");
    let halt = !lower.contains("nohalt");
    // `.*port=([0-9]{1,5}).*`: the last `port=` with digits after it, and at most five of them.
    let port = argument
        .match_indices("port=")
        .filter_map(|(at, _)| {
            let digits: String = argument[at + 5..]
                .chars()
                .take_while(char::is_ascii_digit)
                .collect();
            (!digits.is_empty()).then(|| digits.chars().take(5).collect::<String>())
        })
        .last()
        .and_then(|digits| digits.parse::<u32>().ok());
    Some((port.unwrap_or(server::DEFAULT_PORT.into()), suspend, halt))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_the_argument_as_tlc_does() {
        assert_eq!(parse_argument("nosuspend"), Some((4712, false, true)));
        assert_eq!(
            parse_argument("port=1274,nohalt"),
            Some((1274, true, false))
        );
        assert_eq!(parse_argument("port=0"), Some((0, true, true)));
        assert_eq!(parse_argument("M.tla"), None);
        assert_eq!(parse_argument("port=99999"), Some((99999, true, true)));
        assert_eq!(parse_argument("port=1,port=2"), Some((2, true, true)));
    }
}
