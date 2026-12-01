//! The socket TLC's debugger listens on (`AttachingDebugger.setTool`): it serves one front end
//! at a time, and listens again once that front end goes.

use std::io::{self, BufReader, Write};
use std::net::{SocketAddr, TcpListener};
use std::thread;

use crate::debugger::Debugger;
use crate::wire;

/// The port TLC listens on without `port=`.
pub const DEFAULT_PORT: u16 = 4712;

/// Listens on every address at `port` (0 for one the system picks), as `new ServerSocket(port)`
/// does.
pub fn bind(port: u16) -> io::Result<TcpListener> {
    TcpListener::bind(("0.0.0.0", port))
}

/// What TLC prints each time it waits for a front end, which the VS Code extension waits for.
pub fn listening_line(address: SocketAddr) -> String {
    format!(
        "Debugger is listening on {}\n",
        java_socket_address(address)
    )
}

/// `InetSocketAddress.toString` of a bound address, where the host name of the wildcard
/// address is its literal.
fn java_socket_address(address: SocketAddr) -> String {
    match address {
        SocketAddr::V4(v4) => format!("{0}/{0}:{1}", v4.ip(), v4.port()),
        SocketAddr::V6(v6) => {
            let segments = v6.ip().segments().map(|s| format!("{s:x}")).join(":");
            format!("/[{segments}]:{}", v6.port())
        }
    }
}

/// Serves the debugger on its own thread, front end after front end, and prints the line the
/// front end waits for to `out` each time it listens.
pub fn serve(
    listener: TcpListener,
    debugger: Debugger,
    mut out: impl Write + Send + 'static,
) -> thread::JoinHandle<()> {
    thread::spawn(move || {
        loop {
            if let Ok(address) = listener.local_addr() {
                let _ = out.write_all(listening_line(address).as_bytes());
                let _ = out.flush();
            }
            let Ok((stream, _)) = listener.accept() else {
                return;
            };
            let Ok(writer) = stream.try_clone() else {
                continue;
            };
            debugger.connect(Box::new(writer));
            let mut reader = BufReader::new(stream);
            while let Ok(Some(message)) = wire::read_message(&mut reader) {
                debugger.handle(&message);
            }
            debugger.disconnected();
            if debugger.is_terminated() {
                return;
            }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prints_the_address_as_java_does() {
        assert_eq!(
            listening_line("0.0.0.0:4712".parse().unwrap()),
            "Debugger is listening on 0.0.0.0/0.0.0.0:4712\n"
        );
        assert_eq!(
            java_socket_address("[::]:4712".parse().unwrap()),
            "/[0:0:0:0:0:0:0:0]:4712"
        );
    }
}
