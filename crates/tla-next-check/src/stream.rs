//! The process's standard streams, used as if they block. `O_NONBLOCK` belongs to the
//! open file, not to the descriptor, so another process that shares the pipe or terminal, as a Node
//! parent or sibling does, can set it at any time. Rust's own streams then lose what a full pipe
//! doesn't take, and end an input that has nothing yet.

use std::fs::File;
use std::io::{self, LineWriter, Write};
use std::os::fd::{AsRawFd, FromRawFd};
use std::sync::{Mutex, PoisonError};

const POLLIN: i16 = 1;
const POLLOUT: i16 = 4;

fn wait(descriptor: i32, events: i16) -> io::Result<()> {
    #[repr(C)]
    struct PollFd {
        fd: i32,
        events: i16,
        revents: i16,
    }
    #[cfg(target_os = "macos")]
    type Count = u32;
    #[cfg(not(target_os = "macos"))]
    type Count = std::ffi::c_ulong;
    unsafe extern "C" {
        fn poll(fds: *mut PollFd, count: Count, timeout: i32) -> i32;
    }
    let mut waited = PollFd {
        fd: descriptor,
        events,
        revents: 0,
    };
    // SAFETY: `waited` is one pollfd, which outlives the call.
    if unsafe { poll(&raw mut waited, 1, -1) } < 0 {
        let error = io::Error::last_os_error();
        if error.kind() != io::ErrorKind::Interrupted {
            return Err(error);
        }
    }
    Ok(())
}

/// Waits for standard input to have more, or to end, where a read of it failed only because it
/// doesn't block; whether to read again.
pub fn wait_for_input(error: &io::Error) -> bool {
    error.kind() == io::ErrorKind::WouldBlock && wait(0, POLLIN).is_ok()
}

struct Waiting(File);

impl Write for Waiting {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        const EBADF: i32 = 9;
        loop {
            match self.0.write(bytes) {
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    wait(self.0.as_raw_fd(), POLLOUT)?;
                }
                // A closed stream takes everything, as Rust's own do.
                Err(error) if error.raw_os_error() == Some(EBADF) => return Ok(bytes.len()),
                result => return result,
            }
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

type Shared = Mutex<Option<LineWriter<Waiting>>>;

static STDOUT: Shared = Mutex::new(None);
static STDERR: Shared = Mutex::new(None);

pub struct Stream {
    descriptor: i32,
    capacity: usize,
    shared: &'static Shared,
}

pub fn stdout() -> Stream {
    Stream {
        descriptor: 1,
        capacity: 1024,
        shared: &STDOUT,
    }
}

pub fn stderr() -> Stream {
    Stream {
        descriptor: 2,
        capacity: 0,
        shared: &STDERR,
    }
}

impl Stream {
    fn with<T>(&self, work: impl FnOnce(&mut LineWriter<Waiting>) -> T) -> T {
        let mut shared = self.shared.lock().unwrap_or_else(PoisonError::into_inner);
        work(shared.get_or_insert_with(|| {
            // SAFETY: the file lives in a static, so it never closes the descriptor.
            let file = Waiting(unsafe { File::from_raw_fd(self.descriptor) });
            LineWriter::with_capacity(self.capacity, file)
        }))
    }
}

impl Write for Stream {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.with(|stream| stream.write(bytes))
    }

    fn write_all(&mut self, bytes: &[u8]) -> io::Result<()> {
        self.with(|stream| stream.write_all(bytes))
    }

    fn flush(&mut self) -> io::Result<()> {
        self.with(|stream| stream.flush())
    }
}
