//! `prove-it pcal.trans ...`: the PlusCal translator's own command line (`pcal.trans.runMe`),
//! which writes the translation of a module's algorithm into the module, keeps the module it read
//! in a .old file and writes a .cfg file, printing what the translator prints and exiting as it
//! exits. It prints and writes nothing until it knows the whole run is native.

use std::path::{Path, PathBuf};

use tla_front::pcal::{
    CommandLine, PcalSession, TranslateFailure, TranslatedModule, split_module_lines,
};

use crate::host::{FileKind, Host};
use crate::host_path::Platform;
use crate::messages::Output;
use crate::overlay::FileOperation;

/// What `trans.OutputHelpMessage` prints: the lines of pcal/help.txt.
const HELP: &str = include_str!("pcal_help.txt");

/// PcalParams.version and PcalParams.modDate.
const BANNER: &str = "pcal.trans Version 1.12 of 01 July 2024";

/// `trans.STATUS_EXIT_WITH_ERRORS`, -1, as the JVM's exit status.
const ERROR: i32 = 255;

/// The file trans names as Java's string concatenation does.
fn name_file(input: &str, extension: &str) -> PathBuf {
    PathBuf::from(format!("{input}.{extension}"))
}

enum Read {
    Absent,
    Unreadable,
    /// What Files.readAllLines throws an IOException for: a directory, or bytes that aren't UTF-8.
    Failed,
    Lines(Vec<String>),
}

fn read_lines(host: &dyn Host, path: &Path) -> Read {
    match host.kind(path) {
        FileKind::Absent => return Read::Absent,
        FileKind::Directory => return Read::Failed,
        FileKind::File | FileKind::Other => {}
    }
    let Some(bytes) = host.read_bytes(path) else {
        return Read::Unreadable;
    };
    match String::from_utf8(bytes) {
        Ok(text) => Read::Lines(
            split_module_lines(&text)
                .into_iter()
                .map(str::to_owned)
                .collect(),
        ),
        Err(_) => Read::Failed,
    }
}

/// trans.WriteStringVectorToFile, whose BufferedWriter ends each line as the platform does.
fn write_lines(host: &dyn Host, path: &Path, lines: &[String], is_unix_eol: bool) -> bool {
    let end = match host.platform() {
        _ if is_unix_eol => "\n",
        Platform::Unix => "\n",
        Platform::Windows => "\r\n",
    };
    let text: String = lines.iter().flat_map(|line| [line.as_str(), end]).collect();
    host.write_file(path, text.as_bytes(), false)
}

fn finish(session: &PcalSession, output: &mut Output<'_>, status: i32) -> i32 {
    for line in &session.log {
        let _ = writeln!(output.out, "{line}");
    }
    status
}

/// Runs pcal.trans with the arguments after its class name.
pub fn run_pcal_trans(args: &[String], output: &mut Output<'_>) -> Result<i32, String> {
    let host = output.host;
    let mut session = PcalSession::new();
    session.report_info(BANNER);
    let input = match session.read_command_line(args) {
        CommandLine::Translate(input) => input,
        CommandLine::Help => {
            session.log.extend(HELP.lines().map(str::to_owned));
            return Ok(finish(&session, output, 0));
        }
        CommandLine::Error => return Ok(finish(&session, output, ERROR)),
        CommandLine::NotNative(reason) => return Err(reason),
    };
    if !host.is_file_system() {
        return Err("pcal.trans where it can't write the module".to_owned());
    }
    let module_path = name_file(&input, "tla");
    let source = match read_lines(host, &module_path) {
        Read::Lines(lines) => lines,
        Read::Absent => {
            session.report_failure(&format!("Input file {input}.tla not found"));
            return Ok(finish(&session, output, ERROR));
        }
        Read::Unreadable | Read::Failed => {
            session.report_failure(&format!("Error reading file {input}.tla."));
            return Ok(finish(&session, output, ERROR));
        }
    };
    let text: Vec<&str> = source.iter().map(String::as_str).collect();
    let TranslatedModule {
        lines,
        has_default_initialization,
    } = match session.translate_module(&text) {
        Ok(module) => module,
        Err(TranslateFailure::Error) => return Ok(finish(&session, output, ERROR)),
        Err(TranslateFailure::NotNative(reason)) => return Err(reason),
        Err(TranslateFailure::Fatal(_)) => {
            return Err("the stack trace pcal.trans prints of its exception".to_owned());
        }
    };
    // The .cfg file is read before the module is written, so that a run that declines writes
    // nothing.
    let config_path = name_file(&input, "cfg");
    let existing = if session.writes_config() {
        match read_lines(host, &config_path) {
            Read::Lines(lines) => Some(Some(lines)),
            Read::Absent => Some(None),
            Read::Unreadable => None,
            Read::Failed => {
                return Err("pcal.trans's .cfg file that it can't read".to_owned());
            }
        }
    } else {
        None
    };
    let old_path = name_file(&input, "old");
    if session.keeps_old() {
        // File.delete removes a directory only when it is empty, and File.renameTo fails
        // silently.
        match host.kind(&old_path) {
            FileKind::Directory => {
                return Err("pcal.trans's .old file that is a directory".to_owned());
            }
            FileKind::Absent => {}
            FileKind::File | FileKind::Other => {
                host.apply(&FileOperation::Remove(old_path.clone()));
            }
        }
        host.apply(&FileOperation::Rename(module_path.clone(), old_path));
    }
    if !write_lines(host, &module_path, &lines, session.uses_unix_eol()) {
        session.report_failure(&format!("Could not write file {input}.tla"));
        return Ok(finish(&session, output, ERROR));
    }
    session.report_info(&format!("New file {input}.tla written."));
    if session.writes_config() {
        match existing {
            None => session.report_info(&format!(
                "File {input}.cfg is read only, new version not written."
            )),
            Some(existing) => {
                let config = session.update_config(&input, existing, has_default_initialization);
                if !write_lines(host, &config_path, &config, session.uses_unix_eol()) {
                    session.report_failure(&format!("Could not write file {input}.cfg"));
                    return Ok(finish(&session, output, ERROR));
                }
                session.report_info(&format!("New file {input}.cfg written."));
            }
        }
    }
    Ok(finish(&session, output, 0))
}
