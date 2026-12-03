use std::io;
use std::net::TcpStream;
use std::time::Duration;

use tla_engine::distributed::serve_worker;
use tla_engine::search::{RemoteWorker, Settings};
use tla_ir::Ir;
use tla_values::fingerprint::POLYNOMIALS;

pub(crate) fn welcome(ir: &Ir, settings: &Settings) -> Vec<u8> {
    let mut bytes = Vec::new();
    bytes.extend(POLYNOMIALS[ir.model.fingerprint_index].to_le_bytes());
    bytes.extend((settings.workers as u64).to_le_bytes());
    bytes.extend(ir.model.root_module_name.unwrap_or(u32::MAX).to_le_bytes());
    bytes.push(
        u8::from(settings.compile.is_memo_off)
            | (u8::from(settings.compile.is_epoch_checked) << 1)
            | (u8::from(settings.is_violation_reported) << 2)
            | (u8::from(settings.is_failed_startup_retried) << 3),
    );
    bytes.extend(tla_ir::encode(ir));
    bytes
}

fn worker(bytes: &[u8]) -> io::Result<RemoteWorker> {
    let invalid = |reason| io::Error::new(io::ErrorKind::InvalidData, reason);
    let (header, model) = bytes
        .split_at_checked(21)
        .ok_or_else(|| invalid("short Welcome"))?;
    let polynomial = u64::from_le_bytes(header[..8].try_into().unwrap());
    let workers = u64::from_le_bytes(header[8..16].try_into().unwrap());
    let root = u32::from_le_bytes(header[16..20].try_into().unwrap());
    let flags = header[20];
    let mut ir = tla_ir::decode(model)
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error.to_string()))?;
    ir.model.fingerprint_index = POLYNOMIALS
        .iter()
        .position(|&fp| fp == polynomial)
        .ok_or_else(|| invalid("unknown fingerprint polynomial"))?;
    if (root != u32::MAX && root as usize >= ir.texts.len()) || flags > 15 || workers == 0 {
        return Err(invalid("invalid Welcome settings"));
    }
    ir.model.root_module_name = (root != u32::MAX).then_some(root);
    let settings = Settings {
        workers: usize::try_from(workers).map_err(|_| invalid("worker count too large"))?,
        is_violation_reported: flags & 4 != 0,
        is_failed_startup_retried: flags & 8 != 0,
        compile: tla_engine::Options {
            is_memo_off: flags & 1 != 0,
            is_epoch_checked: flags & 2 != 0,
        },
        ..Settings::default()
    };
    RemoteWorker::new(&ir, &settings)
}

pub(crate) fn connect(host: &str, port: u16, out: &mut dyn io::Write) -> io::Result<TcpStream> {
    let address = crate::distributed_lookup::socket_host(host);
    let mut attempt = 1u32;
    loop {
        match TcpStream::connect((address.as_ref(), port)) {
            Ok(stream) => {
                let _ = stream.set_nodelay(true);
                return Ok(stream);
            }
            Err(error) if error.kind() == io::ErrorKind::ConnectionRefused => {
                let seconds = attempt.isqrt();
                writeln!(
                    out,
                    "Server {host} unreachable, sleeping {seconds}s for server to come online..."
                )?;
                out.flush()?;
                std::thread::sleep(Duration::from_secs(u64::from(seconds)));
                attempt = attempt.saturating_mul(2);
            }
            Err(error) => return Err(error),
        }
    }
}

pub(crate) fn run(
    host: &str,
    port: u16,
    threads: usize,
    out: &mut dyn io::Write,
) -> io::Result<()> {
    let first = connect(host, port, out)?;
    let serve = |stream| {
        serve_worker(stream, |bytes| {
            let mut worker = worker(bytes)?;
            Ok(move |level, run, payload: &[u8]| worker.expand(level, run, payload))
        })
    };
    let address = crate::distributed_lookup::socket_host(host);
    let connections = (1..threads)
        .map(|_| {
            let stream = TcpStream::connect((address.as_ref(), port))?;
            let _ = stream.set_nodelay(true);
            Ok(stream)
        })
        .collect::<io::Result<Vec<_>>>()?;
    std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for stream in connections {
            workers.push(
                std::thread::Builder::new()
                    .stack_size(crate::RUN_STACK_BYTES)
                    .spawn_scoped(scope, move || serve(stream))?,
            );
        }
        let mut results = vec![serve(first)];
        for worker in workers {
            results.push(
                worker
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
            );
        }
        let finished = results.iter().any(Result::is_ok);
        for result in results {
            if let Err(error) = result
                && !(finished
                    && matches!(
                        error.kind(),
                        io::ErrorKind::UnexpectedEof
                            | io::ErrorKind::ConnectionReset
                            | io::ErrorKind::BrokenPipe
                            | io::ErrorKind::ConnectionAborted
                    ))
            {
                return Err(error);
            }
        }
        Ok(())
    })
}
