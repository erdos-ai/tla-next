//! The socket TLC's debugger listens on (`AttachingDebugger.setTool`): it serves one front end
//! at a time, and listens again once that front end goes.

use std::io::{self, BufReader, Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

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

#[derive(Default)]
struct Connection {
    closing: bool,
    stream: Option<Arc<TcpStream>>,
}

#[derive(Clone)]
struct ClientSocket {
    stream: Arc<TcpStream>,
    active: Arc<Mutex<Connection>>,
}

impl ClientSocket {
    fn io<T>(&self, mut operation: impl FnMut(&TcpStream) -> io::Result<T>) -> io::Result<T> {
        loop {
            match operation(&self.stream) {
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    if self.active.lock().unwrap().closing {
                        return Err(io::ErrorKind::ConnectionAborted.into());
                    }
                    thread::sleep(Duration::from_millis(10));
                }
                result => return result,
            }
        }
    }
}

impl Read for ClientSocket {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.io(|mut stream| stream.read(buf))
    }
}

impl Write for ClientSocket {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.io(|mut stream| stream.write(buf))
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Owns the adapter for one checker run, including any client blocked reading a request.
pub struct Server {
    connection: Arc<Mutex<Connection>>,
    address: SocketAddr,
    thread: Option<thread::JoinHandle<()>>,
}

impl Drop for Server {
    fn drop(&mut self) {
        let mut connection = self.connection.lock().unwrap();
        connection.closing = true;
        let stream = connection.stream.take();
        drop(connection);
        if let Some(stream) = stream {
            let _ = stream.shutdown(Shutdown::Both);
        } else {
            let _ = TcpStream::connect(self.address);
        }
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

/// Serves one front end at a time until the run finishes, printing the listening line before
/// returning so even a short `nosuspend` run announces the socket.
pub fn serve(
    listener: TcpListener,
    debugger: Debugger,
    mut out: impl Write + Send + 'static,
) -> Server {
    let address = listener.local_addr().expect("bound debugger socket");
    let announce = move |out: &mut dyn Write| {
        let _ = out.write_all(listening_line(address).as_bytes());
        let _ = out.flush();
    };
    announce(&mut out);
    let connection = Arc::new(Mutex::new(Connection::default()));
    let active = connection.clone();
    let thread = thread::spawn(move || {
        loop {
            let Ok((stream, _)) = listener.accept() else {
                debugger.disconnected();
                return;
            };
            let socket = ClientSocket {
                stream: Arc::new(stream),
                active: Arc::clone(&active),
            };
            {
                let mut connection = active.lock().unwrap();
                if connection.closing {
                    drop(connection);
                    debugger.disconnected();
                    return;
                }
                // Winsock shutdown does not reliably interrupt an outstanding blocking recv.
                if cfg!(windows) && socket.stream.set_nonblocking(true).is_err() {
                    continue;
                }
                connection.stream = Some(Arc::clone(&socket.stream));
            }
            debugger.connect(Box::new(socket.clone()));
            let mut reader = BufReader::new(socket);
            while let Ok(Some(message)) = wire::read_message(&mut reader) {
                debugger.handle(&message);
            }
            debugger.disconnected();
            {
                let mut connection = active.lock().unwrap();
                connection.stream = None;
                if connection.closing {
                    return;
                }
            }
            if debugger.is_terminated() {
                return;
            }
            announce(&mut out);
        }
    });
    let mut wake = address;
    if wake.ip().is_unspecified() {
        wake.set_ip(if wake.is_ipv4() {
            IpAddr::V4(Ipv4Addr::LOCALHOST)
        } else {
            IpAddr::V6(Ipv6Addr::LOCALHOST)
        });
    }
    Server {
        connection,
        address: wake,
        thread: Some(thread),
    }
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
