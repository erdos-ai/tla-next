use crate::args::{Java, Parsed, Stop};
use crate::check::{check_parsed, not_native, package_version};
use crate::messages::{self as code, Level, Output, Printer};

pub const NO_SERVER: &str = "Exception in thread \"main\" java.lang.NullPointerException: Cannot read field \"es\" because \"server\" is null\n\tat tlc2.tool.distributed.TLCServer.main(TLCServer.java:746)";

pub const SERVER: &str = "tlc2.tool.distributed.TLCServer";
pub const WORKER: &str = "tlc2.tool.distributed.TLCWorker";
pub const FP_SET: &str = "tlc2.tool.distributed.fp.DistributedFPSet";

const PORT: &str = "tlc2.tool.distributed.TLCServer.port";
const SHARDS: &str = "tlc2.tool.distributed.TLCServer.expectedFPSetCount";
const THREADS: &str = "tlc2.tool.distributed.TLCWorker.threadCount";
pub const REPORT: &str = "tlc2.tool.distributed.TLCServer.report";
const VETO_CLEANUP: &str = "tlc2.tool.distributed.TLCServer.vetoCleanup";
pub const PROPERTIES: [&str; 5] = [PORT, SHARDS, THREADS, REPORT, VETO_CLEANUP];

fn property<'a>(java: &'a Java, name: &str) -> Option<&'a str> {
    java.distributed_properties
        .iter()
        .rev()
        .find(|(key, _)| key == name)
        .map(|(_, value)| value.as_str())
}

// Integer.getInteger uses Integer.decode; a malformed or overflowing value selects the default.
fn integer(java: &Java, name: &str, default: i32) -> i32 {
    let Some(value) = property(java, name) else {
        return default;
    };
    let unsigned = value.strip_prefix(['-', '+']).unwrap_or(value);
    let (base, digits) = if let Some(hex) = unsigned
        .strip_prefix("0x")
        .or_else(|| unsigned.strip_prefix("0X"))
        .or_else(|| unsigned.strip_prefix('#'))
    {
        (16, hex)
    } else if unsigned.len() > 1 && unsigned.starts_with('0') {
        (8, &unsigned[1..])
    } else {
        (10, unsigned)
    };
    if digits.starts_with(['+', '-']) {
        return default;
    }
    i64::from_str_radix(digits, base)
        .ok()
        .and_then(|number| {
            i32::try_from(if value.starts_with('-') {
                -number
            } else {
                number
            })
            .ok()
        })
        .unwrap_or(default)
}

pub fn port(java: &Java) -> Result<u16, i32> {
    let port = integer(java, PORT, 10997);
    u16::try_from(port).map_err(|_| port)
}

/// TLC disables progress reports with `wait(0)` and throws on a negative interval.
#[derive(Clone, Copy)]
pub enum Report {
    Every(std::time::Duration),
    Never,
    Negative,
}

pub fn report(java: &Java) -> Report {
    match integer(java, REPORT, 60000) {
        0 => Report::Never,
        millis if millis < 0 => Report::Negative,
        millis => Report::Every(std::time::Duration::from_millis(millis as u64)),
    }
}

pub const NEGATIVE_REPORT: &str = "java.lang.IllegalArgumentException\n: timeout value is negative";

pub fn shard_count(java: &Java) -> usize {
    integer(java, SHARDS, 0).max(0) as usize
}

pub fn keep_metadir(java: &Java) -> bool {
    property(java, VETO_CLEANUP).is_some_and(|value| value.eq_ignore_ascii_case("true"))
}

pub fn run(role: &str, args: &[String], java: &Java, output: &mut Output<'_>) -> i32 {
    if cfg!(target_arch = "wasm32") || !output.host.is_file_system() {
        return not_native(output, "distributed checking requires the native binary");
    }
    if java.tlc_version == Some(tla_front::TlcVersion::V1_7_4) {
        return not_native(output, "TLC 1.7.4");
    }
    if let Some(name) = &java.unmodelled_property {
        return not_native(output, &format!("the system property {name}"));
    }
    let version = crate::jar::version_parameter(java, output.host, false)
        .unwrap_or_else(|| format!("Version {} (rev: tla-ts)", package_version()));
    if role == SERVER {
        let _ = writeln!(output.out, "TLC2 TLC Server {version}");
        let parsed = match Parsed::parse_server(args, |line| {
            let _ = writeln!(output.out, "{line}");
        }) {
            Ok(parsed) => parsed,
            Err(Stop::Error { message, is_tool }) => {
                let _ = writeln!(
                    output.out,
                    "{message}\nUsage: java tlc2.tool.TLCServer [-option] inputfile"
                );
                let mut printer = Printer::new(is_tool, true, output);
                printer.print(code::GENERAL, Level::Error, &format!("{}java.lang.NullPointerException\n: Cannot invoke \"tlc2.tool.distributed.TLCApp.getFileName()\" because \"app\" is null", tla_front::errors::UNEXPECTED_HEAD));
                printer.note(NO_SERVER);
                return 1;
            }
            Err(Stop::NotNative(what)) => return not_native(output, &what),
            Err(Stop::Usage | Stop::MissingInvariant { .. }) => {
                unreachable!("TLCApp accepts neither -help nor -inv")
            }
        };
        return check_parsed(parsed, args, java, true, output);
    }
    let title = if role == WORKER {
        "TLC Worker"
    } else {
        "TLC Distributed FP Server"
    };
    let _ = writeln!(output.out, "{title} {version}");
    let [host] = args else {
        let _ = writeln!(
            output.out,
            "Error: Missing hostname of the TLC server to be contacted.\nUsage: java {role} host"
        );
        return 0;
    };
    let threads = integer(java, THREADS, output.host.machine().cores as i32);
    if role == WORKER && threads < 0 {
        let _ = write!(
            output.err,
            "Exception in thread \"main\" java.lang.IllegalArgumentException: count < 0\n\tat java.base/java.util.concurrent.CountDownLatch.<init>(CountDownLatch.java:198)\n\tat tlc2.tool.distributed.TLCWorker.main(TLCWorker.java:306)\n"
        );
        return 1;
    }
    let (kind, name) = if role == WORKER {
        ("worker", "TLCServerWORKER")
    } else {
        ("FPSet", "TLCServer")
    };
    let port = integer(java, PORT, 10997);
    let url = format!("//{host}:{port}/{name}");
    let thrown = match crate::distributed_lookup::lookup(&url, name) {
        Ok(()) => None,
        Err(crate::distributed_lookup::Error::Port(port)) => Some((
            "java.lang.IllegalArgumentException",
            format!("port out of range:{port}"),
        )),
        Err(crate::distributed_lookup::Error::Url(reason)) => {
            Some(("java.net.MalformedURLException", format!("{reason}: {url}")))
        }
        Err(crate::distributed_lookup::Error::Binding) => {
            return not_native(
                output,
                "looking up a different distributed registry binding",
            );
        }
    };
    if let Some((exception, message)) = thrown {
        return client_error(output, kind, host, exception, &message);
    }
    if role == FP_SET {
        crate::transaction::stream_now();
        let _ = output.out.flush();
        return run_shard(host, port as u16, java, output);
    }
    let port = port as u16;
    // TLC workers with zero threads announce readiness immediately after registry lookup.
    let get_date = |output: &mut Output<'_>| {
        let mut printer = Printer::new(false, true, output);
        printer.set_time_zone(java);
        printer.java_date()
    };
    if threads == 0 && get_date(output).is_none() {
        return not_native(output, "the date a distributed worker starts outside UTC");
    }
    crate::transaction::stream_now();
    let _ = output.out.flush();
    let result = if threads == 0 {
        crate::distributed_worker::connect(host, port, output.out).and_then(|_| {
            let date = get_date(output)
                .ok_or_else(|| std::io::Error::other("unknown Java time zone abbreviation"))?;
            writeln!(output.out, "TLC worker with 0 threads ready at: {date}")
        })
    } else {
        crate::distributed_worker::run(host, port, threads as usize, output.out)
    };
    match result {
        Ok(()) => 0,
        Err(reason) => not_native(output, &format!("distributed worker: {reason}")),
    }
}

fn client_error(
    output: &mut Output<'_>,
    kind: &str,
    host: &str,
    exception: &str,
    message: &str,
) -> i32 {
    let mut printer = Printer::new(false, true, output);
    printer.print(
        code::GENERAL,
        Level::Error,
        &format!(
            "{}{exception}\n: {message}",
            tla_front::errors::UNEXPECTED_HEAD
        ),
    );
    printer.line(&format!(
        "Error: Failed to start {kind}  for server {host}.\n{message}"
    ));
    printer.flush();
    0
}

fn run_shard(host: &str, port: u16, java: &Java, output: &mut Output<'_>) -> i32 {
    let stream = match crate::distributed_worker::connect(host, port, output.out) {
        Ok(stream) => stream,
        Err(reason) => {
            return not_native(output, &format!("distributed FPSet connection: {reason}"));
        }
    };
    let _ = writeln!(
        output.err,
        "FPSet instance type is: tlc2.tool.fp.MultiFPSet"
    );
    for _ in 0..2 {
        let _ = writeln!(
            output.err,
            "...with nested instance type: tlc2.tool.fp.MSBDiskFPSet"
        );
    }
    let hostname = hostname(output.host);
    let directory = java
        .temporary_directory
        .as_deref()
        .map_or_else(|| output.host.temp_dir(), std::path::PathBuf::from)
        .join("FPSet");
    let mut ready = false;
    match tla_engine::distributed::serve_shard(stream, &directory, &hostname, |count| {
        if !ready {
            ready = true;
            let _ = writeln!(output.out, "Fingerprint set server at {hostname} is ready.");
        }
        let _ = writeln!(
            output.out,
            "Progress: The number of fingerprints stored at {hostname} is {count}."
        );
        let _ = output.out.flush();
    }) {
        Ok(()) => {
            let _ = writeln!(
                output.out,
                "Exiting TLC Distributed FP Server\n{hostname}, work completed. Thank you!"
            );
            0
        }
        Err(error) => {
            let reason = error.to_string();
            if reason.starts_with("Limit for FPset servers reached (") {
                let message = format!(
                    "RemoteException occurred in server thread; nested exception is: \n\ttlc2.tool.distributed.fp.FPSetManagerException: {reason}"
                );
                client_error(output, "FPSet", host, "java.rmi.ServerException", &message)
            } else if reason == "Not applicable for non-distributed TLCServer" {
                client_error(
                    output,
                    "FPSet",
                    host,
                    "java.lang.UnsupportedOperationException",
                    &reason,
                )
            } else {
                not_native(output, &format!("distributed FPSet: {reason}"))
            }
        }
    }
}

/// TLC creates its registry after model processing and before computing initial states.
pub fn begin(printer: &mut Printer, java: &Java) -> Option<i32> {
    match port(java) {
        Ok(_) => None,
        Err(port) => {
            printer.print(
                code::GENERAL,
                Level::Error,
                &format!(
                    "{}java.lang.IllegalArgumentException\n: Port value out of range: {port}",
                    tla_front::errors::UNEXPECTED_HEAD
                ),
            );
            completed(printer, java);
            Some(0)
        }
    }
}

pub fn hostname(host: &dyn crate::host::Host) -> String {
    host.get_variable("HOSTNAME")
        .or_else(|| host.get_variable("COMPUTERNAME"))
        .unwrap_or_else(|| "localhost".to_owned())
}

pub fn completed(printer: &mut Printer, java: &Java) {
    if shard_count(java) > 0 {
        return;
    }
    printer.print(
        2211,
        Level::None,
        &format!("{}, work completed. Thank you!", hostname(printer.host)),
    );
}

pub fn print_notice(printer: &mut Printer, notice: tla_engine::distributed::Notice, shards: usize) {
    use tla_engine::distributed::Notice;
    let date = printer.date();
    let (code, message) = match notice {
        Notice::ShardRegistered(count) => (
            7009,
            format!("{count} out of {shards} FPSet server(s) registered ({date})"),
        ),
        Notice::ShardLost {
            hostname: shard,
            address,
            last,
        } => {
            printer.line(&format!("Warning: Failed to connect from {} to the fp server at {shard}.\nConnection refused to host: {address}; nested exception is: \n\tjava.net.ConnectException: Connection refused", hostname(printer.host)));
            if last {
                printer.line("Warning: there is no fp server available.");
            }
            printer.flush();
            return;
        }
        Notice::Registered(address) => (
            7001,
            format!("Registration for worker at rmi://{address}/0 completed ({date})"),
        ),
        Notice::Lost(address) => (
            7006,
            format!("TLC worker connection lost rmi://{address}/0 ({date})"),
        ),
    };
    printer.print(code, Level::None, &message);
    printer.flush();
}

pub fn periodic_progress(
    printer: &mut Printer,
    counts: &crate::check::Statistics,
    interval: std::time::Duration,
    last: &mut (i64, u64),
) {
    let rate = |delta: i64| (delta as f64 * 60.0 / interval.as_secs_f64()) as i64;
    let counts = counts.reported_counts(printer);
    progress(
        printer,
        counts,
        rate(counts.generated - last.0),
        rate(counts.distinct as i64 - last.1 as i64),
    );
    *last = (counts.generated, counts.distinct);
}

pub fn progress(
    printer: &mut Printer,
    counts: crate::Counts,
    generated_per_minute: i64,
    distinct_per_minute: i64,
) {
    use crate::summary::{format_count, format_signed_count};
    printer.print(code::PROGRESS, Level::None, &format!(
        "Progress({}) at {}: {} states generated ({} s/min), {} distinct states found ({} ds/min), {} states left on queue.",
        counts.depth, printer.date(), format_signed_count(counts.generated), format_signed_count(generated_per_minute), format_count(counts.distinct), format_signed_count(distinct_per_minute), format_count(counts.queued)
    ));
}

pub fn print_stats(printer: &mut Printer) {
    let workers = std::mem::take(&mut printer.distributed_workers);
    if workers.is_empty() {
        return;
    }
    let date = printer.date();
    for worker in workers {
        let ratio = if worker.lost {
            "n/a".to_owned()
        } else {
            let misses = u128::from(worker.cache_misses);
            let hundredths = (u128::from(worker.cache_hits) * 100 + misses / 2) / misses;
            format!(
                "{}.{:02}",
                crate::summary::format_count((hundredths / 100) as u64),
                hundredths % 100
            )
        };
        printer.print(
            7003,
            Level::None,
            &format!(
                "Worker: rmi://{}/0 Sent: {} Rcvd: {} CacheRatio: {ratio} ({date})",
                worker.address, worker.sent, worker.received
            ),
        );
    }
}

// The initial assignment x = TLCGet(n) unconditionally reads an undefined worker register.
// Other operator uses can fail differently, e.g. TLCSet through a Java override in Init.
pub fn initial_register_read(ir: &tla_ir::Ir) -> bool {
    use tla_ir::{NodeKind, Resolution};
    let node = |mut id| {
        for _ in 0..=ir.definitions.len() + 1 {
            let kind = &ir.nodes.arena[id as usize].kind;
            id = match kind {
                NodeKind::Reference(target) => *target,
                NodeKind::Definition(definition) => definition.body,
                NodeKind::Identifier(name)
                    if let Resolution::Definition(index) = name.resolution =>
                {
                    ir.definitions[index as usize]
                }
                _ => return Some(kind),
            }
        }
        None
    };
    let Some(NodeKind::Apply { name, args }) = node(ir.model.init) else {
        return false;
    };
    if &*ir.texts[name.text as usize] != "=" {
        return false;
    }
    let [variable, value] = args[..] else {
        return false;
    };
    if !matches!(node(variable), Some(NodeKind::Identifier(name)) if matches!(name.resolution, Resolution::Variable(_)))
    {
        return false;
    }
    let Some(NodeKind::Apply { name, args }) = node(value) else {
        return false;
    };
    let Resolution::Builtin(index) = name.resolution else {
        return false;
    };
    let [register] = args[..] else {
        return false;
    };
    &*ir.texts[ir.builtins[index as usize].name as usize] == "TLCGet"
        && matches!(node(register), Some(NodeKind::Number(n)) if *n >= 0)
}
