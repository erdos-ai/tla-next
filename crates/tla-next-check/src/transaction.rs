use std::cell::{Cell, RefCell};
use std::io::{self, Write};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use tla_engine::clock::Instant;

use crate::messages::Output;

const HOLD: Duration = Duration::from_secs(2);

enum Decline {
    Message(String),
    Thrown,
}

#[derive(Default)]
struct ScopeState {
    decline: Option<Decline>,
    shards: Option<Arc<tla_engine::distributed::ShardCheckpoints>>,
    cleanup_shards: bool,
    interactive: bool,
    hold_until_end: bool,
}

thread_local! {
    static DECLINES: RefCell<Vec<ScopeState>> = const { RefCell::new(Vec::new()) };
    static HELD_SINCE: Cell<Option<Instant>> = const { Cell::new(None) };
    static LOWERING: Cell<u32> = const { Cell::new(0) };
}

#[cfg(test)]
thread_local! {
    static IS_LOWERING_SLOW: Cell<bool> = const { Cell::new(false) };
}

pub(crate) fn holding_through<T>(lower: impl FnOnce() -> T) -> T {
    struct Lowering;
    impl Drop for Lowering {
        fn drop(&mut self) {
            LOWERING.with(|lowering| lowering.set(lowering.get() - 1));
        }
    }
    LOWERING.with(|lowering| lowering.set(lowering.get() + 1));
    let _lowering = Lowering;
    let lowered = lower();
    #[cfg(test)]
    if IS_LOWERING_SLOW.with(Cell::get) {
        let past = Instant::now()
            .checked_sub(HOLD)
            .expect("a moment before the hold");
        HELD_SINCE.with(|since| since.set(Some(past)));
    }
    lowered
}

struct Scope {
    active: bool,
}

impl Scope {
    fn new() -> Self {
        DECLINES.with(|stack| {
            let mut stack = stack.borrow_mut();
            if stack.is_empty() {
                HELD_SINCE.with(|since| since.set(Some(Instant::now())));
            }
            stack.push(ScopeState::default());
        });
        Self { active: true }
    }

    fn finish(mut self) -> ScopeState {
        self.active = false;
        pop()
    }
}

fn pop() -> ScopeState {
    DECLINES.with(|stack| {
        let mut stack = stack.borrow_mut();
        let state = stack.pop().unwrap_or_default();
        if stack.is_empty() {
            HELD_SINCE.with(|since| since.set(None));
        }
        state
    })
}

impl Drop for Scope {
    fn drop(&mut self) {
        if self.active {
            pop();
        }
    }
}

pub(crate) fn start_interactive_output() {
    DECLINES.with(|stack| {
        if let Some(scope) = stack.borrow_mut().last_mut() {
            scope.interactive = true;
        }
    });
}

pub(crate) fn hold_until_end() {
    DECLINES.with(|stack| {
        if let Some(scope) = stack.borrow_mut().last_mut() {
            scope.hold_until_end = true;
        }
    });
}

pub(crate) fn get_hold_left() -> Option<Duration> {
    if cfg!(target_arch = "wasm32") {
        return None;
    }
    if LOWERING.with(Cell::get) > 0
        || DECLINES.with(|stack| {
            stack
                .borrow()
                .last()
                .is_some_and(|scope| scope.hold_until_end)
        })
    {
        return HELD_SINCE.with(Cell::get).map(|_| HOLD);
    }
    if DECLINES.with(|stack| stack.borrow().last().is_some_and(|scope| scope.interactive)) {
        return None;
    }
    HELD_SINCE
        .with(Cell::get)
        .map(|since| HOLD.saturating_sub(since.elapsed()))
        .filter(|left| !left.is_zero())
}

pub(crate) fn stream_now() {
    #[cfg(not(target_arch = "wasm32"))]
    HELD_SINCE.with(|since| since.set(Instant::now().checked_sub(HOLD)));
}

fn is_streaming() -> bool {
    if cfg!(target_arch = "wasm32") {
        return false;
    }
    HELD_SINCE.with(Cell::get).is_some()
        && get_hold_left().is_none()
        && !DECLINES.with(|stack| {
            stack
                .borrow()
                .last()
                .is_some_and(|scope| scope.decline.is_some())
        })
}

pub(crate) fn retain_shards(server: &tla_engine::distributed::Coordinator) {
    if server.shard_count() > 0 {
        DECLINES.with(|stack| {
            if let Some(scope) = stack.borrow_mut().last_mut() {
                scope.shards = Some(server.shard_checkpoints());
            }
        });
    }
}

pub(crate) fn cleanup_shards() {
    DECLINES.with(|stack| {
        if let Some(scope) = stack.borrow_mut().last_mut() {
            scope.cleanup_shards = true;
        }
    });
}

pub(crate) fn mark_declined(reason: &str) {
    DECLINES.with(|stack| {
        if let Some(current) = stack.borrow_mut().last_mut() {
            current.decline = Some(Decline::Message(reason.to_string()));
        }
    });
}

pub(crate) fn mark_thrown() {
    DECLINES.with(|stack| {
        if let Some(current) = stack.borrow_mut().last_mut() {
            current.decline = Some(Decline::Thrown);
        }
    });
}

struct Spool<'p> {
    parent: &'p mut dyn Write,
    is_streaming: bool,
    held: Arc<Mutex<Held>>,
}

#[derive(Default)]
struct Held {
    #[cfg(unix)]
    is_error: bool,
    memory: Vec<u8>,
    #[cfg(not(target_arch = "wasm32"))]
    file: Option<(std::fs::File, std::path::PathBuf)>,
}

impl Held {
    fn drain(&mut self, out: &mut dyn Write) -> io::Result<()> {
        #[cfg(not(target_arch = "wasm32"))]
        if let Some((mut file, path)) = self.file.take() {
            use std::io::{Seek, SeekFrom};
            let copied = file
                .flush()
                .and_then(|()| file.seek(SeekFrom::Start(0)))
                .and_then(|_| io::copy(&mut file, out));
            drop(file);
            let _ = std::fs::remove_file(path);
            copied?;
        }
        let held = std::mem::take(&mut self.memory);
        out.write_all(&held)
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn discard(&mut self) {
        if let Some((file, path)) = self.file.take() {
            drop(file);
            let _ = std::fs::remove_file(path);
        }
    }
}

static SPOOLS: Mutex<Vec<Arc<Mutex<Held>>>> = Mutex::new(Vec::new());

static SPOOLING: Mutex<()> = Mutex::new(());

thread_local! {
    static SPOOLING_DEPTH: Cell<u32> = const { Cell::new(0) };
}

fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

fn spooling<R>(change: impl FnOnce() -> R) -> R {
    struct Depth;
    impl Drop for Depth {
        fn drop(&mut self) {
            SPOOLING_DEPTH.with(|depth| depth.set(depth.get() - 1));
        }
    }
    let outer = SPOOLING_DEPTH.with(|depth| {
        let outer = depth.get();
        depth.set(outer + 1);
        outer
    });
    let _depth = Depth;
    let _guard = (outer == 0).then(|| lock(&SPOOLING));
    change()
}

impl<'p> Spool<'p> {
    #[cfg(not(target_arch = "wasm32"))]
    const MEMORY_LIMIT: usize = 4 * 1024 * 1024;

    fn new(parent: &'p mut dyn Write, is_error: bool) -> Self {
        #[cfg(unix)]
        let held = Held {
            is_error,
            ..Held::default()
        };
        #[cfg(not(unix))]
        let held = {
            let _ = is_error;
            Held::default()
        };
        let held = Arc::new(Mutex::new(held));
        spooling(|| lock(&SPOOLS).push(Arc::clone(&held)));
        Self {
            parent,
            is_streaming: false,
            held,
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn spill(held: &mut Held) {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(0);
        for _ in 0..32 {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("tla-next-output-{}-{id}", std::process::id()));
            let mut options = std::fs::OpenOptions::new();
            options.read(true).write(true).create_new(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                options.mode(0o600);
            }
            match options.open(&path) {
                Ok(mut file) => {
                    if file.write_all(&held.memory).is_ok() {
                        held.memory.clear();
                        held.file = Some((file, path));
                    } else {
                        drop(file);
                        let _ = std::fs::remove_file(path);
                    }
                    return;
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(_) => return,
            }
        }
    }

    fn commit(&mut self) -> io::Result<()> {
        spooling(|| lock(&self.held).drain(self.parent))
    }

    fn is_streamed(&mut self) -> io::Result<bool> {
        if !self.is_streaming && is_streaming() {
            self.is_streaming = true;
            self.commit()?;
        }
        Ok(self.is_streaming)
    }

    fn hold(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let mut held = lock(&self.held);
        #[cfg(not(target_arch = "wasm32"))]
        {
            if held.file.is_none()
                && held.memory.len().saturating_add(bytes.len()) > Self::MEMORY_LIMIT
            {
                Self::spill(&mut held);
            }
            if let Some((file, _)) = &mut held.file {
                match file.write(bytes) {
                    Ok(written) => return Ok(written),
                    Err(_) => {
                        use std::io::{Read, Seek, SeekFrom};
                        file.seek(SeekFrom::Start(0))?;
                        let mut recovered = Vec::new();
                        file.read_to_end(&mut recovered)?;
                        held.discard();
                        held.memory = recovered;
                    }
                }
            }
        }
        held.memory.extend_from_slice(bytes);
        Ok(bytes.len())
    }
}

impl Write for Spool<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        spooling(|| {
            if self.is_streamed()? {
                return self.parent.write(bytes);
            }
            self.hold(bytes)
        })
    }

    fn flush(&mut self) -> io::Result<()> {
        spooling(|| {
            if self.is_streamed()? {
                return self.parent.flush();
            }
            #[cfg(not(target_arch = "wasm32"))]
            if let Some((file, _)) = &mut lock(&self.held).file {
                return file.flush();
            }
            Ok(())
        })
    }
}

impl Drop for Spool<'_> {
    fn drop(&mut self) {
        spooling(|| {
            lock(&SPOOLS).retain(|held| !Arc::ptr_eq(held, &self.held));
            #[cfg(not(target_arch = "wasm32"))]
            lock(&self.held).discard();
        });
    }
}

/// Prints what the spools hold to the process's standard output and error, outermost first, and
/// leaves `SPOOLING` held, so that nothing changes them after: for the binary's interrupt handler,
/// which then ends the process. Each write it makes counts its bytes in `printed`, so the handler
/// can tell a print that goes on from one that waits.
#[cfg(unix)]
fn print_held(printed: &std::sync::atomic::AtomicU64) {
    use crate::stream;

    struct Counted<'a, W: Write>(W, &'a std::sync::atomic::AtomicU64);
    impl<W: Write> Write for Counted<'_, W> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let written = self.0.write(bytes)?;
            self.1
                .fetch_add(written as u64, std::sync::atomic::Ordering::Relaxed);
            Ok(written)
        }
        fn flush(&mut self) -> io::Result<()> {
            self.0.flush()
        }
    }
    let guard = lock(&SPOOLING);
    let spools = lock(&SPOOLS);
    for is_error in [false, true] {
        for held in spools.iter() {
            let mut held = lock(held);
            if held.is_error != is_error {
                continue;
            }
            let _ = if is_error {
                held.drain(&mut Counted(stream::stderr(), printed))
            } else {
                held.drain(&mut Counted(stream::stdout(), printed))
            };
        }
    }
    let _ = stream::stdout().flush();
    let _ = stream::stderr().flush();
    std::mem::forget(guard);
}

/// Has an interrupt (SIGINT) or a termination request (SIGTERM) first print what the run holds,
/// as TLC, which prints each line as it goes, has printed it by then, and then end the process
/// as the signal does by default. The binary calls this once, before the run, whose standard
/// output and error are the process's.
#[cfg(unix)]
pub fn flush_held_on_interrupt() {
    use std::io::Read;
    use std::os::unix::io::AsRawFd;
    use std::os::unix::net::UnixStream;
    use std::sync::atomic::{AtomicI32, Ordering};

    const SIGINT: i32 = 2;
    const SIGTERM: i32 = 15;
    const SIG_DFL: usize = 0;
    static NOTIFY: AtomicI32 = AtomicI32::new(-1);

    unsafe extern "C" {
        fn signal(signal: i32, handler: usize) -> usize;
        fn raise(signal: i32) -> i32;
        fn write(descriptor: i32, bytes: *const std::ffi::c_void, length: usize) -> isize;
    }

    extern "C" fn on_signal(number: i32) {
        let descriptor = NOTIFY.load(Ordering::Relaxed);
        if descriptor >= 0 {
            let byte = number as u8;
            // SAFETY: `write` is async-signal-safe, and the byte outlives the call.
            unsafe {
                write(descriptor, (&raw const byte).cast(), 1);
            }
        }
    }

    let Ok((sender, mut receiver)) = UnixStream::pair() else {
        return;
    };
    NOTIFY.store(sender.as_raw_fd(), Ordering::Relaxed);
    std::mem::forget(sender);
    let watcher = std::thread::Builder::new()
        .name("interrupt".into())
        .spawn(move || {
            let mut number = [0u8];
            if receiver.read_exact(&mut number).is_err() {
                return;
            }
            // The run's own thread may be blocked writing to an output nobody reads, holding
            // `SPOOLING` or the output's lock, and the print may block on such an output too.
            // TLC's process ends on the signal whatever it is writing, as the binary did before
            // it held its output, so the print runs on a thread of its own, and the process ends
            // once it is done or as soon as it has printed nothing for a while.
            let printed = Arc::new(std::sync::atomic::AtomicU64::new(0));
            let (done, is_done) = std::sync::mpsc::channel::<()>();
            let printer = Arc::clone(&printed);
            let printing = std::thread::Builder::new()
                .name("interrupt-print".into())
                .spawn(move || {
                    print_held(&printer);
                    let _ = done.send(());
                });
            if printing.is_ok() {
                let mut seen = 0;
                while let Err(std::sync::mpsc::RecvTimeoutError::Timeout) =
                    is_done.recv_timeout(Duration::from_secs(1))
                {
                    let now = printed.load(Ordering::Relaxed);
                    if now == seen {
                        break;
                    }
                    seen = now;
                }
            }
            // SAFETY: restoring the default action and raising the signal again ends the
            // process as the signal would have without the handler.
            unsafe {
                signal(i32::from(number[0]), SIG_DFL);
                raise(i32::from(number[0]));
            }
        });
    if watcher.is_err() {
        return;
    }
    const SIG_IGN: usize = 1;
    let handler = on_signal as extern "C" fn(i32) as usize;
    for number in [SIGINT, SIGTERM] {
        // SAFETY: the handler only calls `write`, which is async-signal-safe. A signal the
        // process was started ignoring, as a shell starts a background job ignoring SIGINT,
        // stays ignored.
        unsafe {
            if signal(number, handler) == SIG_IGN {
                signal(number, SIG_IGN);
            }
        }
    }
}

#[cfg(not(unix))]
pub fn flush_held_on_interrupt() {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RunOutcome {
    Completed { status: i32 },
    Declined { status: i32, streamed: bool },
    RestoreFailed { status: i32 },
}

impl RunOutcome {
    pub(crate) fn status(self) -> i32 {
        match self {
            Self::Completed { status }
            | Self::Declined { status, .. }
            | Self::RestoreFailed { status } => status,
        }
    }

    pub(crate) fn printed(self) -> bool {
        !matches!(
            self,
            Self::Declined {
                streamed: false,
                ..
            }
        )
    }
}

pub(crate) fn run(
    output: &mut Output<'_>,
    action: impl FnOnce(&mut Output<'_>) -> i32,
) -> RunOutcome {
    let scope = Scope::new();
    let written = tla_values::written::mark();
    let mut stdout = Spool::new(&mut *output.out, false);
    let mut stderr = Spool::new(&mut *output.err, true);
    let mut staged = Output {
        out: &mut stdout,
        err: &mut stderr,
        host: output.host,
        outcome: output.outcome.clone(),
    };
    let status = action(&mut staged);
    let outcome = staged.outcome;
    let scope = scope.finish();
    let is_streamed = stdout.is_streaming || stderr.is_streaming;
    let unrestored = match scope.decline {
        Some(_) => tla_values::written::restore(written),
        None => {
            tla_values::written::release(written);
            Vec::new()
        }
    };
    if let Some(shards) = scope.shards
        && (scope.decline.is_some() || scope.cleanup_shards)
        && let Err(error) = shards.rollback()
    {
        let _ = writeln!(
            stderr.parent,
            "tla-next: couldn't restore fingerprint server checkpoints: {error}"
        );
        return RunOutcome::RestoreFailed { status: 1 };
    }
    if let (Some(decline), false) = (&scope.decline, unrestored.is_empty()) {
        let reason = match decline {
            Decline::Message(reason) => reason.as_str(),
            Decline::Thrown => "a decline of the host's",
        };
        for failure in &unrestored {
            let _ = writeln!(
                stderr.parent,
                "tla-next: a run that wasn't native ({reason}) couldn't put back {} as it found it: {}",
                failure.path.display(),
                failure.error
            );
        }
        return RunOutcome::RestoreFailed { status };
    }
    match &scope.decline {
        Some(Decline::Message(_)) if stderr.is_streaming => {}
        Some(Decline::Message(reason)) => {
            let _ = writeln!(stderr.parent, "tla-next: not native yet: {reason}");
        }
        Some(Decline::Thrown) => {
            output.outcome = outcome;
        }
        None => {
            let _ = stdout.commit();
            let _ = stderr.commit();
            output.outcome = outcome;
            return RunOutcome::Completed { status };
        }
    }
    RunOutcome::Declined {
        status,
        streamed: is_streamed,
    }
}

#[cfg(test)]
mod tests {
    use std::io::Write;

    use super::{RunOutcome, Spool, mark_declined, run};
    use crate::{Outcome, Output, SystemHost};

    #[test]
    fn nested_decline_drops_only_that_specs_output() {
        let host = SystemHost::new(None);
        let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
        let mut output = Output {
            out: &mut stdout,
            err: &mut stderr,
            host: &host,
            outcome: Outcome::default(),
        };
        let status = run(&mut output, |outer| {
            writeln!(outer.out, "first").unwrap();
            let child = run(outer, |inner| {
                writeln!(inner.out, "discard").unwrap();
                writeln!(inner.err, "discard diagnostic").unwrap();
                mark_declined("unsupported model");
                1
            });
            assert_eq!(
                child,
                RunOutcome::Declined {
                    status: 1,
                    streamed: false
                }
            );
            writeln!(outer.out, "third").unwrap();
            1
        });
        assert_eq!(status, RunOutcome::Completed { status: 1 });
        assert_eq!(stdout, b"first\nthird\n");
        assert_eq!(stderr, b"tla-next: not native yet: unsupported model\n");
    }

    #[test]
    fn error_exit_and_diagnostic_text_do_not_imply_decline() {
        let host = SystemHost::new(None);
        let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
        let mut output = Output {
            out: &mut stdout,
            err: &mut stderr,
            host: &host,
            outcome: Outcome::default(),
        };
        let status = run(&mut output, |inner| {
            writeln!(inner.out, "TLC error").unwrap();
            writeln!(inner.err, "tla-next: not native yet: text from an error").unwrap();
            1
        });
        assert_eq!(status, RunOutcome::Completed { status: 1 });
        assert_eq!(stdout, b"TLC error\n");
        assert_eq!(stderr, b"tla-next: not native yet: text from an error\n");
    }

    #[test]
    fn source_host_thrown_decline_remains_typed_without_output() {
        let host = SystemHost::new(None);
        let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
        let mut output = Output {
            out: &mut stdout,
            err: &mut stderr,
            host: &host,
            outcome: Outcome::default(),
        };
        let status = run(&mut output, |outer| {
            let child = run(outer, |inner| {
                writeln!(inner.out, "discard").unwrap();
                inner.outcome.thrown = Some(crate::Thrown::NotNative("source uncertainty"));
                super::mark_thrown();
                1
            });
            assert_eq!(
                child,
                RunOutcome::Declined {
                    status: 1,
                    streamed: false
                }
            );
            child.status()
        });
        assert_eq!(status, RunOutcome::Completed { status: 1 });
        assert!(matches!(
            output.outcome.thrown,
            Some(crate::Thrown::NotNative("source uncertainty"))
        ));
        assert!(stdout.is_empty());
        assert!(stderr.is_empty());
    }

    #[cfg(unix)]
    #[test]
    fn a_decline_that_cannot_put_a_file_back_says_so() {
        let directory =
            std::env::temp_dir().join(format!("tla-next-unrestored-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        let file = directory.join("out");
        let host = SystemHost::new(None);
        let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
        let mut output = Output {
            out: &mut stdout,
            err: &mut stderr,
            host: &host,
            outcome: Outcome::default(),
        };
        let outcome = run(&mut output, |inner| {
            tla_values::written::keep_file(&file).unwrap();
            std::fs::create_dir(&file).unwrap();
            writeln!(inner.out, "discard").unwrap();
            mark_declined("unsupported model");
            1
        });
        let _ = std::fs::remove_dir_all(&directory);
        assert_eq!(outcome, RunOutcome::RestoreFailed { status: 1 });
        assert!(stdout.is_empty());
        let stderr = String::from_utf8(stderr).unwrap();
        assert!(!stderr.contains("not native yet: "), "{stderr}");
        assert!(
            stderr.starts_with(
                "tla-next: a run that wasn't native (unsupported model) couldn't put back "
            ),
            "{stderr}"
        );
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn large_output_spills_and_removes_its_temporary_file() {
        let mut output = Vec::new();
        let mut spool = Spool::new(&mut output, false);
        let content = vec![b'x'; Spool::MEMORY_LIMIT + 1];
        spool.write_all(&content).unwrap();
        let path = spool
            .held
            .lock()
            .unwrap()
            .file
            .as_ref()
            .map(|(_, path)| path.clone());
        spool.commit().unwrap();
        if let Some(path) = &path {
            assert!(!path.exists());
        }
        drop(spool);
        assert_eq!(output, content);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn a_slow_lowering_prints_the_result_of_the_configured_builtin() {
        let directory = std::env::temp_dir().join(format!("hold-lowering-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(
            directory.join("M.tla"),
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        )
        .unwrap();
        let host = SystemHost::new(None);
        let run = |name: &str, generate_trace: bool| {
            std::fs::write(
                directory.join("M.cfg"),
                format!("INIT Init\nNEXT Next\nINVARIANT {name}\n"),
            )
            .unwrap();
            let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
            let mut output = Output {
                out: &mut stdout,
                err: &mut stderr,
                host: &host,
                outcome: Outcome::default(),
            };
            let mut args = vec!["-workers".to_owned(), "1".to_owned()];
            if !generate_trace {
                args.push("-noGenerateSpecTE".to_owned());
            }
            args.push(directory.join("M.tla").to_string_lossy().into_owned());
            super::IS_LOWERING_SLOW.with(|slow| slow.set(true));
            let status = crate::check::run(&args, &mut output);
            super::IS_LOWERING_SLOW.with(|slow| slow.set(false));
            (
                status,
                String::from_utf8(stdout).unwrap(),
                String::from_utf8(stderr).unwrap(),
            )
        };
        for (trace, module) in [(true, "Integers"), (false, "Naturals")] {
            let (status, stdout, stderr) = run("Nat", trace);
            assert_eq!(status, 151, "{stdout}{stderr}");
            assert!(stderr.is_empty(), "{stderr}");
            assert!(stdout.lines().any(|line| line == format!("Error: The invariant of Nat is equal to <Java Method: public static tlc2.value.impl.Value tlc2.module.{module}.Nat()>")), "{stdout}");
        }
        let (status, stdout, stderr) = run("BOOLEAN", true);
        std::fs::remove_dir_all(&directory).unwrap();
        assert_eq!(status, 1, "{stderr}");
        assert_eq!(stdout, "");
        assert_eq!(
            stderr,
            "tla-next: not native yet: a name the configuration gives that is an operator of a standard module\n"
        );
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn a_decline_as_the_model_lowers_prints_nothing_however_long_it_takes() {
        let host = SystemHost::new(None);
        let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
        let mut output = Output {
            out: &mut stdout,
            err: &mut stderr,
            host: &host,
            outcome: Outcome::default(),
        };
        let outcome = run(&mut output, |inner| {
            writeln!(inner.out, "held").unwrap();
            super::holding_through(|| {
                let past = tla_engine::clock::Instant::now()
                    .checked_sub(super::HOLD)
                    .expect("a moment before the hold");
                super::HELD_SINCE.with(|since| since.set(Some(past)));
                assert!(super::get_hold_left().is_some());
                writeln!(inner.out, "still held").unwrap();
                mark_declined("unsupported model");
                writeln!(inner.err, "tla-next: not native yet: unsupported model").unwrap();
            });
            1
        });
        assert_eq!(
            outcome,
            RunOutcome::Declined {
                status: 1,
                streamed: false
            }
        );
        assert_eq!(stdout, b"");
        assert_eq!(stderr, b"tla-next: not native yet: unsupported model\n");
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn output_streams_after_the_hold_and_a_later_decline_follows_it() {
        let host = SystemHost::new(None);
        let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
        let mut output = Output {
            out: &mut stdout,
            err: &mut stderr,
            host: &host,
            outcome: Outcome::default(),
        };
        let outcome = run(&mut output, |inner| {
            writeln!(inner.out, "held").unwrap();
            assert!(super::get_hold_left().is_some());
            let past = tla_engine::clock::Instant::now()
                .checked_sub(super::HOLD)
                .expect("a moment before the hold");
            super::HELD_SINCE.with(|since| since.set(Some(past)));
            assert!(super::get_hold_left().is_none());
            writeln!(inner.out, "streamed").unwrap();
            mark_declined("unsupported model");
            writeln!(inner.err, "tla-next: not native yet: unsupported model").unwrap();
            1
        });
        assert_eq!(
            outcome,
            RunOutcome::Declined {
                status: 1,
                streamed: true
            }
        );
        assert_eq!(stdout, b"held\nstreamed\n");
        assert_eq!(stderr, b"tla-next: not native yet: unsupported model\n");
        assert!(super::HELD_SINCE.with(std::cell::Cell::get).is_none());
    }
}
