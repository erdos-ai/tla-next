use std::path::{Path, PathBuf};
use std::time::SystemTime;

use tla_engine::search::Advice;
use tla_front::model::{ClassOrigin, JavaProfile, ParentRuntime};
use tla_front::tlc_messages::CodedError;
use tla_trace::{Held, Rebuilder, Reply};

use crate::args::{Java, get_java_launch};
use crate::check::not_native;
use crate::front::{Read, read_front};
use crate::host::{Entry, FileDescription, FileKind, Files, Host, Machine};
use crate::host_path::Platform;
use crate::jar::{get_tools_jar, is_174};
use crate::messages::Output;
use crate::overlay::FileOperation;
use crate::resolve::get_module_directories;
use crate::stack::on_search_stack;
use crate::time::format_logged_date;
use crate::trace::format_print;
use crate::zone::Zone;

const MODULE: &str = "tlarepl";

const DEFINITION: &str = "replvalue";

/// The modules the REPL's module extends, without the Community Modules', which TLC adds where
/// their jar is on the class path.
const EXTENDED: &str = "Reals,Sequences,Bags,FiniteSets,TLC,Randomization";

// TLC never evaluates ALIAS in the REPL. It keeps the expression definition in the IR.
const CONFIGURATION: &str = "INIT replinit\nNEXT replnext\nALIAS replvalue\n";

/// The module the REPL writes for an expression, each line ended as `BufferedWriter.newLine`
/// ends it on the platform.
pub(crate) fn get_module(expression: &str, line_end: &str) -> String {
    [
        "---- MODULE tlarepl ----",
        &format!("EXTENDS {EXTENDED}"),
        "VARIABLE replvar",
        "replinit == replvar = 0",
        "replnext == replvar' = 0",
        &format!("{DEFINITION} == {expression}"),
        "====",
    ]
    .iter()
    .flat_map(|line| [line, line_end])
    .collect()
}

struct ReplHost<'h> {
    host: &'h dyn Host,
    path: PathBuf,
    source: String,
}

impl Host for ReplHost<'_> {
    fn platform(&self) -> Platform {
        self.host.platform()
    }
    fn kind(&self, path: &Path) -> FileKind {
        if path == self.path {
            FileKind::File
        } else {
            self.host.kind(path)
        }
    }
    fn real_path(&self, path: &Path) -> Option<PathBuf> {
        if path == self.path {
            Some(self.path.clone())
        } else {
            self.host.real_path(path)
        }
    }
    fn current_dir(&self) -> PathBuf {
        self.host.current_dir()
    }
    fn temp_dir(&self) -> PathBuf {
        self.host.temp_dir()
    }
    fn read_text(&self, path: &Path) -> Option<String> {
        if path == self.path {
            Some(self.source.clone())
        } else {
            self.host.read_text(path)
        }
    }
    fn read_bytes(&self, path: &Path) -> Option<Vec<u8>> {
        self.host.read_bytes(path)
    }
    fn load_module(&self, directories: &[&Path], name: &str) -> Result<Option<String>, PathBuf> {
        self.host.load_module(directories, name)
    }
    fn load_class(&self, directories: &[&Path], name: &str) -> Option<(PathBuf, Vec<u8>)> {
        self.host.load_class(directories, name)
    }
    fn modeled_parent_runtime(&self, is_java_launch: bool) -> ParentRuntime {
        self.host.modeled_parent_runtime(is_java_launch)
    }
    fn class_origin(&self, directories: &[&Path], name: &str) -> ClassOrigin {
        self.host.class_origin(directories, name)
    }
    fn get_file_describer<'h>(&'h self, _: &Files) -> FileDescription<'h> {
        // The REPL captures SANY's parsing progress in ToolIO. Only the errors reach the user.
        Box::new(|name, _| Ok(format!("{name}.tla")))
    }
    fn get_variable(&self, name: &str) -> Option<String> {
        self.host.get_variable(name)
    }
    fn now(&self) -> SystemTime {
        self.host.now()
    }
    fn zone(&self) -> &Zone {
        self.host.zone()
    }
    fn zone_id(&self) -> Option<String> {
        self.host.zone_id()
    }
    fn machine(&self) -> &Machine {
        self.host.machine()
    }
    fn is_complete(&self) -> bool {
        self.host.is_complete()
    }
    fn is_checking_several(&self) -> bool {
        self.host.is_checking_several()
    }
    fn large_region_advice(&self) -> Option<Advice> {
        self.host.large_region_advice()
    }
    fn write_file(&self, path: &Path, bytes: &[u8], is_appended: bool) -> bool {
        self.host.write_file(path, bytes, is_appended)
    }
    fn create_file(
        &self,
        path: &Path,
    ) -> Result<Box<dyn std::io::Write + '_>, Option<std::io::Error>> {
        self.host.create_file(path)
    }
    fn keep_file(&self, path: &Path) -> bool {
        self.host.keep_file(path)
    }
    fn prepare_write(&self, path: &Path) {
        self.host.prepare_write(path);
    }
    fn open_failure(&self, path: &Path, is_written: bool) -> Option<String> {
        self.host.open_failure(path, is_written)
    }
    fn can_write(&self, path: &Path) -> bool {
        self.host.can_write(path)
    }
    fn list_directory(&self, path: &Path) -> Option<Vec<Entry>> {
        self.host.list_directory(path)
    }
    fn apply(&self, operation: &FileOperation) -> bool {
        self.host.apply(operation)
    }
    fn has_direct_file_access(&self) -> bool {
        self.host.has_direct_file_access()
    }
    fn apply_staged(&self, operation: &FileOperation) -> bool {
        self.host.apply_staged(operation)
    }
    fn is_file_system(&self) -> bool {
        self.host.is_file_system()
    }
    fn read_spec_file(&self, path: &str) -> Option<Vec<u8>> {
        self.host.read_spec_file(path)
    }
    fn spec_files_read(&self) -> Vec<(String, Option<Vec<u8>>)> {
        self.host.spec_files_read()
    }
    fn is_plain(&self) -> bool {
        self.host.is_plain()
    }
}

fn evaluate(
    expression: &str,
    java: &Java,
    host: &dyn Host,
    (held, is_first): (&mut Held, bool),
) -> Result<String, String> {
    let platform = host.platform();
    let jar = java
        .class_path
        .as_deref()
        .and_then(|class_path| get_tools_jar(class_path, platform));
    let java_profile = java.origin_profile(jar);
    // `Class.forName("tlc2.overrides.CommunityModules")`, whose modules the REPL extends too.
    if java_profile == JavaProfile::Opaque {
        return Err(
            "the REPL with a class path beyond the jar, which may hold the Community Modules"
                .into(),
        );
    }
    let directory = host.temp_dir().join(MODULE).to_string_lossy().into_owned();
    let main_file = platform.join(&directory, MODULE);
    let spec_path = format!("{main_file}.tla");
    // TLC's resolver looks where TLC runs before the REPL's directory.
    if host.is_file(&host.current_dir().join(format!("{MODULE}.tla"))) {
        return Err("the REPL where a tlarepl.tla is".into());
    }
    if host.is_file(&host.current_dir().join(format!("{MODULE}.cfg"))) {
        return Err("the REPL where a tlarepl.cfg is".into());
    }
    let host = ReplHost {
        host,
        path: PathBuf::from(&spec_path),
        source: get_module(expression, platform.line_end()),
    };
    let mut directories = vec![String::new()];
    directories.extend(
        get_module_directories(platform, &main_file, &java.libraries)
            .into_iter()
            .filter(|directory| !directory.is_empty()),
    );
    let read = read_front(
        &spec_path,
        CONFIGURATION,
        true,
        &Files {
            parent_runtime: host.modeled_parent_runtime(true),
            java_profile,
            spec: Path::new(&spec_path),
            main_file: &main_file,
            directories: &directories,
            temporary: java.temporary_directory.as_deref(),
            metadir: None,
            jar,
            is_174: false,
            root_extendees: &[],
            appended: "",
            runtime: Default::default(),
            lint_codes: tla_front::report::LintCodes {
                is_suppressed: false,
                is_elevated: false,
            },
            sany_callers: None,
        },
        &host,
        false,
        0,
    );
    let front = match read {
        Ok(Read::Model(front)) => front,
        // SANY rejects the module: the tool fails with `EC.TLC_PARSING_FAILED` and SANY's errors
        // as its parameters (`SpecProcessor.processSpec`), which the REPL prints as Java prints
        // an array of them, and SANY's report stays in the messages `ToolIO` records.
        Ok(Read::Failed(failure)) if failure.error.is_none() && failure.exception.is_none() => {
            return match get_sany_errors(&failure.sany) {
                Some(errors) => Ok(format_failure(
                    expression,
                    &format!("[{}]", errors.join(", ")),
                    platform.line_end(),
                )),
                None => Err("the REPL on a module SANY rejects".into()),
            };
        }
        // The REPL prints module-processing error parameters in Java array format.
        Ok(Read::Failed(failure)) => {
            return match failure
                .error
                .as_ref()
                .filter(|_| failure.exception.is_none())
                .and_then(get_processing_parameter)
            {
                Some(parameter) => Ok(format_failure(
                    expression,
                    &format!("[{parameter}]"),
                    platform.line_end(),
                )),
                None => Err("the REPL on a module TLC fails to process".into()),
            };
        }
        Ok(Read::UnknownInInvariant(_)) => unreachable!("the REPL names no invariant"),
        Err(reason) => return Err(reason),
    };
    let ir = tla_ir::decode(&front.ir).map_err(|error| format!("the REPL's IR: {error:?}"))?;
    // `TLC.JavaTime`, which drops the sign bit of the seconds since the epoch.
    let java_time = host
        .now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .map_or(0, |since| (since.as_secs() as i32) & i32::MAX);
    let replied = on_search_stack(|| {
        Rebuilder::new(&ir).and_then(|mut rebuilder| rebuilder.reply(held, java_time, is_first))
    })
    .map_err(|unsupported| unsupported.0)?;
    // `TLC.OUTPUT`, which the REPL flushes once the evaluation ends: after the text of a
    // failure, which it prints as it catches it, and before the value, which `main` prints.
    let printed: String = replied
        .printed
        .iter()
        .map(|values| format!("{}\n", format_print(values)))
        .collect();
    // The REPL's PrintT leaves on one line a value TLC's printer breaks elsewhere.
    if printed.lines().count() != replied.printed.len() {
        return Err("the REPL on a print of a value TLC's printer breaks".into());
    }
    Ok(match replied.reply {
        Reply::Value(text) => format!("{printed}{text}{}", platform.line_end()),
        Reply::Failed(text) => format!(
            "{}{printed}",
            format_failure(expression, &text, platform.line_end())
        ),
    })
}

// 2222 is TLC_CONFIG_VALUE_NOT_ASSIGNED_TO_CONSTANT_PARAM.
// 2244 is TLC_CANT_HANDLE_REAL_NUMBERS.
fn get_processing_parameter(error: &CodedError) -> Option<&str> {
    match error.code {
        2222 => error
            .text
            .strip_prefix("The constant parameter ")?
            .strip_suffix(" is not assigned a value by the configuration file."),
        2244 => error.text.strip_prefix("TLC can't handle real numbers.\n"),
        _ => None,
    }
}

// `printf("Error evaluating expression: '%s'%n%s%n")`: Java ends each of the two lines as the
// platform does, and writes the text's own line feeds as they are, as it does a print's.
fn format_failure(expression: &str, text: &str, line_end: &str) -> String {
    format!("Error evaluating expression: '{expression}'{line_end}{text}{line_end}")
}

/// Runs `tlc2.REPL` with one argument, the expression it evaluates. TLC's REPL exits with 0
/// whatever it finds (`main`).
pub(crate) fn run(args: &[String], java: &Java, output: &mut Output<'_>) -> i32 {
    let [expression] = args else {
        return not_native(output, "the REPL's interactive session");
    };
    match evaluate(
        expression,
        java,
        output.host,
        (&mut Held::new(&java.properties), true),
    ) {
        Ok(text) => {
            let _ = output.out.write_all(text.as_bytes());
            0
        }
        Err(reason) => not_native(output, &reason),
    }
}

const PROMPT: &str = "(tla+) ";

const DUMB_TERMINAL: &str = "org.jline.utils.Log logr\nWARNING: Unable to create a system terminal, creating a dumb terminal (enable debug logging for more information)";

// Whether JLine takes the terminal's type for a dumb one, which it then makes without a warning
// (`TerminalBuilder.doBuild`'s `forceDumb`).
fn is_dumb(terminal_type: Option<&str>) -> bool {
    terminal_type.is_some_and(|name| name == "dumb" || name.starts_with("dumb-color"))
}

fn field_names(line: &str) -> Vec<&str> {
    let is_word = |character: char| character.is_ascii_alphanumeric() || character == '_';
    let mut names = Vec::new();
    let mut rest = line;
    let mut offset = 0;
    while let Some(start) = rest.find(is_word) {
        let end = rest[start..]
            .find(|character| !is_word(character))
            .map_or(rest.len(), |length| start + length);
        let word = &rest[start..end];
        let before = line[..offset + start].trim_end();
        let after = rest[end..].trim_start();
        let is_typed = (before.ends_with('[') || before.ends_with(','))
            && after
                .strip_prefix(':')
                .is_some_and(|rest| !rest.starts_with(['>', ':', '=']));
        let is_selected = before.ends_with('.') && !before.ends_with("..");
        let is_name = word.contains(|character: char| character.is_ascii_alphabetic());
        if is_name && (after.starts_with("|->") || is_typed || is_selected) {
            names.push(word);
        }
        offset += end;
        rest = &rest[end..];
    }
    names
}

fn blank_strings_and_comments(line: &str) -> String {
    let mut code = String::with_capacity(line.len());
    let mut rest = line;
    while !rest.is_empty() {
        let held = if rest.starts_with('"') {
            let mut end = rest.len();
            let mut is_escaped = false;
            for (index, character) in rest.char_indices().skip(1) {
                match character {
                    '"' if !is_escaped => {
                        end = index + 1;
                        break;
                    }
                    '\\' => is_escaped = !is_escaped,
                    _ => is_escaped = false,
                }
            }
            end
        } else if rest.starts_with("\\*") {
            rest.len()
        } else if rest.starts_with("(*") {
            // Comments nest.
            let (mut depth, mut end) = (0usize, 0);
            while end < rest.len() {
                if rest[end..].starts_with("(*") {
                    depth += 1;
                    end += 2;
                } else if rest[end..].starts_with("*)") {
                    depth -= 1;
                    end += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    end += rest[end..].chars().next().map_or(1, char::len_utf8);
                }
            }
            end
        } else {
            let length = rest.chars().next().map_or(0, char::len_utf8);
            code.push_str(&rest[..length]);
            rest = &rest[length..];
            continue;
        };
        code.extend(std::iter::repeat_n(' ', held));
        rest = &rest[held..];
    }
    code
}

// Why the binary doesn't follow TLC on a line of a session whatever the line evaluates to. JLine
// expands `!` and a leading `^` from the lines before it. And TLC orders a record's fields by
// when it first met their names: for the first line, as SANY reads it, before the modules it
// extends; for a later one, after every name of those modules, of the lines before it and of the
// strings they built (`"b" \o "b"` before `[c |-> 1, bb |-> 2]`), which the binary doesn't keep.
// Where that order can show only in a printed record, the line runs and declines only on printing
// one (`Line::RunsUnlessARecordPrints`).
fn decline_line(line: &str, is_first: bool) -> Result<Line, &'static str> {
    if line
        .chars()
        .any(|character| character.is_control() && character != '\t')
    {
        return Err("the REPL on a line with a control character");
    }
    if line.contains('!') || line.starts_with('^') {
        return Err("the REPL on a line JLine may expand from its history");
    }
    let code = blank_strings_and_comments(line);
    let mut names = field_names(&code);
    names.sort_unstable();
    names.dedup();
    if is_first || names.len() < 2 || holds_records_apart(&code, false) {
        return Ok(Line::Runs);
    }
    if holds_records_apart(&code, true) {
        return Ok(Line::RunsUnlessARecordPrints);
    }
    Err(SEVERAL_FIELDS)
}

fn prints_a_record(reply: &str, line: &str) -> bool {
    let reply = reply.replacen(&format!("Error evaluating expression: '{line}'"), "", 1);
    blank_strings_and_comments(&reply).contains("|->")
}

const SEVERAL_FIELDS: &str = "the REPL on a record of several fields after a session's first line";

#[derive(Debug, PartialEq, Eq)]
enum Line {
    Runs,
    RunsUnlessARecordPrints,
}

// Whether a line of several field names can only keep each in a record of its own that no set
// holds and nothing merges: TLC orders the fields of one record, and the records of one set, by
// when it first met their names. So every record written has one field, and the line writes
// nothing else but numerals, TRUE, FALSE, strings and what joins them without a set: no brace,
// no `@@`, no operator after a backslash and no other name. With `is_several_held`, a record may
// have several fields and a field may be selected (`[a |-> 1, b |-> 2].a`): the order of its
// fields can then still show where a record prints, but nowhere else.
fn holds_records_apart(code: &str, is_several_held: bool) -> bool {
    if code.contains(['{', '@', '\\']) {
        return false;
    }
    let is_word = |character: char| character.is_ascii_alphanumeric() || character == '_';
    let mut records: Vec<Option<&str>> = Vec::new();
    let mut rest = code;
    while let Some(character) = rest.chars().next() {
        if character == '[' {
            records.push(None);
        } else if character == ']' {
            records.pop();
        }
        if !is_word(character) {
            rest = &rest[character.len_utf8()..];
            continue;
        }
        let end = rest
            .find(|character| !is_word(character))
            .unwrap_or(rest.len());
        let word = &rest[..end];
        let before = code[..code.len() - rest.len()].trim_end();
        let is_selected = before.ends_with('.') && !before.ends_with("..");
        rest = &rest[end..];
        if rest.trim_start().starts_with("|->") {
            match records.last_mut() {
                Some(field) if is_several_held || field.is_none_or(|name| name == word) => {
                    *field = Some(word);
                }
                _ => return false,
            }
        } else if is_several_held && is_selected {
            continue;
        } else if word.contains(|character: char| character.is_ascii_alphabetic())
            && word != "TRUE"
            && word != "FALSE"
        {
            return false;
        }
    }
    true
}

/// Runs `tlc2.REPL` without an expression as its one argument, where the command line asks for
/// that: the session, which reads an expression a line and prints each one's value after a
/// prompt, until the input ends. None for any other command line.
///
/// TLC reads the lines with JLine. Where the input isn't a terminal JLine reads it as it comes,
/// which the binary follows; at a terminal JLine edits the line and draws it with the terminal's
/// own codes, which declines. TLC also keeps the lines in `~/.tlaplus/history.repl` and reports
/// the session to its statistics, neither of which the binary does.
pub(crate) fn run_session(args: &[String], output: &mut Output<'_>) -> Option<i32> {
    let host = output.host;
    let platform = host.platform();
    let launch = get_java_launch(args, platform)?;
    if launch.main_class != "tlc2.REPL" || launch.args.len() == 1 {
        return None;
    }
    let java = &launch.java;
    let decline = |output: &mut Output<'_>, reason: &str| Some(not_native(output, reason));
    if platform == Platform::Windows {
        return decline(output, "the REPL's session on Windows");
    }
    if let Some(variable) = crate::front::JVM_OPTION_VARIABLES
        .into_iter()
        .find(|variable| {
            host.get_variable(variable)
                .is_some_and(|set| !set.is_empty())
        })
    {
        return decline(output, &format!("the REPL's session with {variable} set"));
    }
    if let Some(property) = java.unmodelled_property.as_deref().or(java
        .properties
        .iter()
        .map(String::as_str)
        .find(|name| name.starts_with("org.jline.") || *name == "user.home"))
    {
        return decline(output, &format!("the system property {property}"));
    }
    let jar = java
        .class_path
        .as_deref()
        .and_then(|class_path| get_tools_jar(class_path, platform));
    match jar.map(|jar| is_174(host, jar)) {
        Some(Ok(true)) => return decline(output, "TLC 1.7.4"),
        Some(Err(reason)) => return decline(output, &format!("the version of the jar: {reason}")),
        _ => {}
    }
    if java.origin_profile(jar) == JavaProfile::Opaque {
        return decline(
            output,
            "the REPL with a class path beyond the jar, which may hold the Community Modules",
        );
    }
    if host.is_input_terminal() {
        return decline(
            output,
            "the REPL's session at a terminal, whose lines JLine edits and draws",
        );
    }
    if !is_dumb(host.get_variable("TERM").as_deref()) {
        let given = java.time_zone.as_deref().filter(|id| !id.is_empty());
        let zone = given.and_then(Zone::from_java_id);
        let _ = writeln!(
            output.err,
            "{} {DUMB_TERMINAL}",
            format_logged_date(host.now(), zone.as_ref().unwrap_or(host.zone()))
        );
    }
    let _ = writeln!(
        output.out,
        "Welcome to the TLA+ REPL!\n{}\nEnter a constant-level TLA+ expression.",
        crate::check::version_message()
    );
    let mut is_first = true;
    let mut held = Held::new(&java.properties);
    loop {
        let _ = write!(output.out, "{PROMPT}");
        let _ = output.out.flush();
        let Some((bytes, is_ended)) = host.read_line() else {
            return Some(0);
        };
        let Ok(line) = String::from_utf8(bytes) else {
            return decline(output, "the REPL on a line that isn't UTF-8");
        };
        if !is_ended {
            if !line.chars().all(char::is_whitespace) {
                let _ = writeln!(output.err, "Warning: ignoring partial line '{line}'");
            }
            return Some(0);
        }
        let evaluated = match decline_line(&line, is_first) {
            Err(reason) => Err(reason.to_owned()),
            Ok(Line::Runs) => evaluate(&line, java, host, (&mut held, is_first)),
            Ok(Line::RunsUnlessARecordPrints) => evaluate(&line, java, host, (&mut held, is_first))
                .and_then(|text| {
                    if prints_a_record(&text, &line) {
                        Err(SEVERAL_FIELDS.to_owned())
                    } else {
                        Ok(text)
                    }
                }),
        };
        match evaluated {
            Ok(text) => {
                let _ = output.out.write_all(text.as_bytes());
                let _ = output.out.flush();
            }
            Err(reason) => {
                let _ = writeln!(output.out);
                return decline(output, &reason);
            }
        }
        is_first = false;
    }
}

// The errors SANY's report lists (`Errors.toString`), each as `ErrorDetails.toString` words it:
// the report's one list of them, `*** Errors: <count>`, each followed by two empty lines, which
// ends the report. None where the report doesn't end so, as with warnings after them.
fn get_sany_errors(report: &str) -> Option<Vec<&str>> {
    const HEADING: &str = "*** Errors: ";
    let start = report.find(HEADING)? + HEADING.len();
    if report[start..].contains(HEADING) {
        return None;
    }
    let (count, listed) = report[start..].split_once("\n\n")?;
    let count: usize = count.parse().ok()?;
    let mut errors: Vec<&str> = listed.split("\n\n\n").collect();
    let rest = errors.pop()?;
    (count > 0 && errors.len() == count && rest.trim().is_empty()).then_some(errors)
}

#[cfg(test)]
mod tests {
    use super::{Line, decline_line, field_names, get_module, get_sany_errors, prints_a_record};

    #[test]
    fn the_module_is_the_one_tlc_writes() {
        assert_eq!(
            get_module("1 + 1", "\n"),
            "---- MODULE tlarepl ----\nEXTENDS Reals,Sequences,Bags,FiniteSets,TLC,Randomization\nVARIABLE replvar\nreplinit == replvar = 0\nreplnext == replvar' = 0\nreplvalue == 1 + 1\n====\n"
        );
    }

    #[test]
    fn the_errors_are_those_the_report_lists() {
        let report = "Semantic errors:\n\n*** Errors: 2\n\nline 6, col 14 to line 6, col 14 of module tlarepl\n\nUnknown operator: `x'.\n\n\nline 6, col 18 to line 6, col 18 of module tlarepl\n\nUnknown operator: `y'.\n\n\n";
        assert_eq!(
            get_sany_errors(report),
            Some(vec![
                "line 6, col 14 to line 6, col 14 of module tlarepl\n\nUnknown operator: `x'.",
                "line 6, col 18 to line 6, col 18 of module tlarepl\n\nUnknown operator: `y'.",
            ])
        );
    }

    #[test]
    fn a_report_that_lists_more_after_its_errors_gives_none() {
        let report = "*** Errors: 1\n\nIn module tlarepl\n\nIt failed\n\n\n*** Warnings: 1\n\nline 1\n\nA warning\n\n\n";
        assert_eq!(get_sany_errors(report), None);
    }

    #[test]
    fn the_field_names_are_those_written_as_a_record_s() {
        assert_eq!(
            field_names("[a |-> 1, bb: {2}].c + r.d + Len(x) + 1..2 + m..n"),
            vec!["a", "bb", "c", "d"]
        );
    }

    #[test]
    fn a_line_declines_where_the_session_before_it_changes_what_tlc_prints() {
        assert_eq!(decline_line("[bb |-> 1, a |-> 2]", true), Ok(Line::Runs));
        assert_eq!(
            decline_line("[bb |-> 1, a |-> 2]", false),
            Ok(Line::RunsUnlessARecordPrints)
        );
        assert_eq!(decline_line("[b |-> 1, b |-> 2].b", false), Ok(Line::Runs));
        assert!(decline_line("!!", true).is_err());
        assert!(decline_line("^1^2", true).is_err());
        assert_eq!(decline_line("1 + 1", false), Ok(Line::Runs));
        assert_eq!(decline_line("\"a: b:\"", false), Ok(Line::Runs));
        assert_eq!(decline_line("(1 :> 2) @@ (3 :> 4)", false), Ok(Line::Runs));
        assert_eq!(decline_line("<<1..2, 3..4>>", false), Ok(Line::Runs));
        assert_eq!(
            decline_line("LET m == 1 n == 2 IN <<m..n, n..m>>", false),
            Ok(Line::Runs)
        );
        assert_eq!(
            decline_line("\\A x \\in Nat : \\E y \\in Int : x = y", false),
            Ok(Line::Runs)
        );
        assert!(decline_line("LET r == [a |-> 1] IN r.a + r.b", false).is_err());
        assert_eq!(
            decline_line("1 (* outer (* inner *) a: b: *) + 2", false),
            Ok(Line::Runs)
        );
        assert!(decline_line("[a : {1}, b : {2}]", false).is_err());
        assert_eq!(
            decline_line("1 (* a: b: *) + 2 \\* c |-> d |->", false),
            Ok(Line::Runs)
        );
        assert_eq!(
            decline_line("[a |-> \"x\\\"\", b |-> 2]", false),
            Ok(Line::RunsUnlessARecordPrints)
        );
        assert_eq!(
            decline_line("<<[a |-> 1], [b |-> \"x\"]>>", false),
            Ok(Line::Runs)
        );
        assert_eq!(decline_line("[a |-> [b |-> TRUE]]", false), Ok(Line::Runs));
        assert!(decline_line("{[a |-> 1], [b |-> 2]}", false).is_err());
        assert!(decline_line("[a |-> 1] @@ [b |-> 2]", false).is_err());
        assert!(decline_line("<<[a |-> 1], [b |-> 2]>> \\o <<>>", false).is_err());
        assert!(decline_line("<<[a |-> 1], [b |-> Nat]>>", false).is_err());
        assert_eq!(
            decline_line("<<[a |-> 1].a, [b |-> 2].b>>", false),
            Ok(Line::RunsUnlessARecordPrints)
        );
        assert_eq!(
            decline_line("[a |-> 1, b |-> 2].a", false),
            Ok(Line::RunsUnlessARecordPrints)
        );
        assert!(decline_line("[a |-> 1, b |-> 2].a + Len(<<>>)", false).is_err());
        assert_eq!(
            decline_line("[a |-> 1, b |-> 2]. a", false),
            Ok(Line::RunsUnlessARecordPrints)
        );
        assert_eq!(
            decline_line("[a |-> 1, b |-> 2].(* c *)a", false),
            Ok(Line::RunsUnlessARecordPrints)
        );
    }

    #[test]
    fn a_reply_prints_a_record_only_outside_its_strings_and_echo() {
        let line = "[a |-> 1, b |-> 2].a = TRUE";
        assert!(!prints_a_record(
            &format!(
                "Error evaluating expression: '{line}'\nAttempted to check equality of integer 1 with non-integer:\nTRUE\n"
            ),
            line
        ));
        assert!(!prints_a_record("\"|->\"\n", "[a |-> \"|->\", b |-> 2].a"));
        assert!(prints_a_record(
            "<<[a |-> 1, b |-> 2]>>\n",
            "<<[a |-> 1, b |-> 2]>>"
        ));
    }
}
