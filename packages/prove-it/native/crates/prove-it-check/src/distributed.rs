use crate::args::{Java, Parsed, Stop};
use crate::check::{check_parsed, not_native, package_version};
use crate::messages::{self as code, Level, Output, Printer};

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

pub fn port(java: &Java) -> Option<u16> {
    u16::try_from(integer(java, PORT, 10997)).ok()
}

pub fn report_interval(java: &Java) -> Option<std::time::Duration> {
    let millis = integer(java, REPORT, 60000);
    (millis > 0).then(|| std::time::Duration::from_millis(millis as u64))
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
                printer.note("Exception in thread \"main\" java.lang.NullPointerException: Cannot read field \"es\" because \"server\" is null\n\tat tlc2.tool.distributed.TLCServer.main(TLCServer.java:746)");
                return 1;
            }
            Err(Stop::NotNative(what)) => return not_native(output, &what),
            Err(Stop::Usage | Stop::MissingInvariant { .. }) => {
                unreachable!("TLCApp accepts neither -help nor -inv")
            }
        };
        if parsed
            .get_codes("-maxSetSize")
            .into_iter()
            .any(|bound| bound as usize > tla_values::SET_BOUND)
        {
            return not_native(output, "distributed expansion with a raised -maxSetSize");
        }
        if integer(java, SHARDS, 0) > 0 {
            return not_native(output, "distributed fingerprint servers");
        }
        if port(java).is_none() || report_interval(java).is_none() {
            return not_native(output, "the distributed server port or progress interval");
        }
        if parsed.has("-recover")
            || parsed
                .first("-checkpoint")
                .is_some_and(|value| value.parse::<i32>() != Ok(0))
        {
            return not_native(output, "distributed checkpoint and recovery");
        }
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
    if role == FP_SET {
        return not_native(output, "distributed fingerprint servers");
    }
    let Some(port) = port(java) else {
        return not_native(output, "the distributed server port");
    };
    let threads = integer(java, THREADS, output.host.machine().cores as i32);
    if threads < 1 {
        return not_native(output, "a nonpositive distributed worker thread count");
    }
    crate::transaction::stream_now();
    let _ = output.out.flush();
    match crate::distributed_worker::run(host, port, threads as usize, output.out) {
        Ok(()) => 0,
        Err(reason) => not_native(output, &format!("distributed worker: {reason}")),
    }
}

pub fn hostname(host: &dyn crate::host::Host) -> String {
    host.get_variable("HOSTNAME")
        .or_else(|| host.get_variable("COMPUTERNAME"))
        .unwrap_or_else(|| "localhost".to_owned())
}

pub fn completed(printer: &mut Printer) {
    printer.print(
        2211,
        Level::None,
        &format!("{}, work completed. Thank you!", hostname(printer.host)),
    );
}

pub fn print_notice(printer: &mut Printer, notice: tla_engine::distributed::Notice) {
    use tla_engine::distributed::Notice;
    let date = printer.date();
    let (code, message) = match notice {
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
    last: &mut (u64, u64),
) {
    let rate = |now: u64, before: u64| {
        (now.saturating_sub(before) as f64 * 60.0 / interval.as_secs_f64()) as u64
    };
    progress(
        printer,
        counts,
        rate(counts.generated, last.0),
        rate(counts.distinct, last.1),
    );
    *last = (counts.generated, counts.distinct);
}

pub fn progress(
    printer: &mut Printer,
    counts: &crate::check::Statistics,
    generated_per_minute: u64,
    distinct_per_minute: u64,
) {
    use crate::summary::format_count;
    printer.print(code::PROGRESS, Level::None, &format!(
        "Progress({}) at {}: {} states generated ({} s/min), {} distinct states found ({} ds/min), {} states left on queue.",
        counts.depth, printer.date(), format_count(counts.generated), format_count(generated_per_minute), format_count(counts.distinct), format_count(distinct_per_minute), format_count(counts.queued)
    ));
}

pub fn print_stats(printer: &mut Printer, workers: &[tla_engine::distributed::WorkerStats]) {
    let date = printer.date();
    for worker in workers {
        let ratio = if worker.lost {
            "n/a".to_owned()
        } else {
            format!(
                "{:.2}",
                worker.cache_hits as f64 / worker.cache_misses as f64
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
