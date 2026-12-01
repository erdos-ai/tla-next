//! `prove-it tla2sany.SANY ...`: SANY's own command line (`tla2sany.drivers.SANY.SANYmain`), which
//! parses, analyzes and level-checks each module it names, and lints the user's modules, printing
//! what SANY prints and exiting as it exits.

use std::path::{Path, PathBuf};

use tla_front::TlcVersion;
use tla_front::errors::FrontError;
use tla_front::get_standard_module;
use tla_front::report::{
    LintCodes, RECORD_FIELD_NAME_CLASH, ReportOptions, SanyPhases, get_sany_text_of,
    get_standard_root_text,
};

use crate::args::Java;
use crate::host::Files;
use crate::host_path::get_stem;
use crate::messages::{Output, get_sany_code};
use crate::resolve::get_missing_spec_message;

/// What `SANY.printUsage` prints, for -help and for no arguments, through `UsageGenerator`.
const USAGE: &str = include_str!("sany_usage.txt");

/// `SanyExitCode.ERROR`, -1, as the JVM's exit status.
const ERROR: i32 = 255;
/// `SanyExitCode.SEMANTIC_ANALYSIS_OR_LEVEL_CHECKING_FAILURE`.
const SEMANTIC_FAILURE: i32 = 4;

const VERSION: &str = "Version 2.2 created 08 July 2020";

/// The switches SANYmain0 reads before the first file name. Each of -s, -l, -g and -d toggles its
/// phase, so that naming one twice turns it back.
#[derive(Default)]
struct Switches {
    skips_semantic_analysis: bool,
    skips_level_checking: bool,
    skips_linting: bool,
    is_debugging: bool,
    has_error_codes: bool,
    suppressed: Vec<(i32, &'static str)>,
    as_errors: Vec<(i32, &'static str)>,
}

enum Parsed {
    Run(Switches, usize),
    /// What SANY prints and its exit status, where the command line ends the run.
    Exit(String, i32),
}

/// Java's `String.split` by commas, which drops the empty strings at the end, but of an empty text.
fn split_java(text: &str) -> Vec<&str> {
    let mut parts: Vec<&str> = text.split(',').collect();
    if !text.is_empty() {
        while parts.last() == Some(&"") {
            parts.pop();
        }
    }
    parts
}

/// `ErrorCode.fromStandardValue` of each comma-separated token, as -suppressMessages and
/// -messagesAsErrors read them.
fn read_codes(
    option: &str,
    list: &str,
    is_suppressing: bool,
) -> Result<Vec<(i32, &'static str)>, String> {
    let mut codes = Vec::new();
    for token in split_java(list) {
        // Java's String.trim drops every character up to the space.
        let token = token.trim_matches(|character: char| character <= ' ');
        let Ok(code) = token.parse::<i32>() else {
            return Err(format!("Error: {option}: not an integer: {token}\n"));
        };
        let Some((name, is_error)) = get_sany_code(code) else {
            return Err(format!("Error: {option}: unknown message code: {token}\n"));
        };
        if is_suppressing && is_error {
            return Err(format!(
                "Error: {option}: code {token} is an error and cannot be suppressed.\n"
            ));
        }
        codes.push((code, name));
    }
    Ok(codes)
}

fn parse_switches(args: &[String]) -> Result<Parsed, String> {
    if args.is_empty() {
        return Ok(Parsed::Exit(USAGE.to_owned(), ERROR));
    }
    let mut switches = Switches::default();
    let mut index = 0;
    while index < args.len() {
        let arg = args[index].as_str();
        if arg.is_empty() {
            return Err("SANY's exception on an empty argument".to_owned());
        }
        if !arg.starts_with('-') {
            break;
        }
        let lower = arg.to_lowercase();
        match arg {
            "-S" | "-s" => switches.skips_semantic_analysis ^= true,
            "-L" | "-l" => switches.skips_level_checking ^= true,
            "-G" | "-g" => switches.skips_linting ^= true,
            "-D" | "-d" => switches.is_debugging ^= true,
            "-STAT" | "-stat" => {}
            _ if lower == "-error-codes" => switches.has_error_codes = true,
            _ if lower == "-suppressmessages" || lower == "-messagesaserrors" => {
                let is_suppressing = lower == "-suppressmessages";
                let option = if is_suppressing {
                    "-suppressMessages"
                } else {
                    "-messagesAsErrors"
                };
                index += 1;
                let Some(list) = args.get(index) else {
                    return Ok(Parsed::Exit(
                        format!("Error: {option} requires a comma-separated list of codes.\n"),
                        ERROR,
                    ));
                };
                match read_codes(option, list, is_suppressing) {
                    Ok(codes) if is_suppressing => switches.suppressed.extend(codes),
                    Ok(codes) => switches.as_errors.extend(codes),
                    Err(message) => return Ok(Parsed::Exit(message, ERROR)),
                }
            }
            _ if lower == "-help" => return Ok(Parsed::Exit(USAGE.to_owned(), 0)),
            _ => {
                return Ok(Parsed::Exit(
                    format!("Invalid option: {arg}\nTry 'SANY -help' for more information.\n"),
                    ERROR,
                ));
            }
        }
        index += 1;
    }
    if index == args.len() {
        return Ok(Parsed::Exit(
            "At least 1 filename is required.\nTry 'SANY -help' for more information.\n".to_owned(),
            ERROR,
        ));
    }
    let mut both: Vec<&'static str> = switches
        .suppressed
        .iter()
        .filter(|(code, _)| switches.as_errors.iter().any(|(other, _)| other == code))
        .map(|&(_, name)| name)
        .collect();
    both.dedup();
    match both.as_slice() {
        [] => Ok(Parsed::Run(switches, index)),
        [name] => Ok(Parsed::Exit(
            format!(
                "Error: The following codes were set to both -suppressMessages and -messagesAsErrors: [{name}]\n"
            ),
            ERROR,
        )),
        // SANY prints the codes in the order of a HashSet of them.
        _ => Err("several codes both suppressed and made errors".to_owned()),
    }
}

/// Runs SANY with the arguments after its class name, or returns why the binary doesn't.
pub fn run_sany(args: &[String], java: &Java, output: &mut Output<'_>) -> Result<i32, String> {
    let (switches, first) = match parse_switches(args)? {
        Parsed::Exit(text, status) => {
            let _ = write!(output.out, "{text}");
            return Ok(status);
        }
        Parsed::Run(switches, first) => (switches, first),
    };
    // The explorer reads commands from stdin, and at its end prompts forever.
    if switches.is_debugging {
        return Err("SANY's -d, its semantic graph explorer".to_owned());
    }
    // SANY resolves a root module and its imports against `System.getProperty("user.dir")`
    // (`SimpleFilenameToStream.searchUserDirOrCWD`), which the binary takes as its own directory.
    if java.properties.iter().any(|name| name == "user.dir") {
        return Err("SANY with the system property user.dir".to_owned());
    }
    // SANY looks for a module on the class path after TLA-Library's directories
    // (`ClasspathResourceLocator(cl, "")`), which the binary models only for the tools jar.
    // Without `-cp`, the JVM takes its class path from CLASSPATH.
    if java.class_path.is_none() && output.host.get_variable("CLASSPATH").is_some() {
        return Err("SANY's modules on a class path from CLASSPATH".to_owned());
    }
    if let Some(class_path) = &java.class_path {
        let delimiter = output.host.platform().delimiter();
        let jar = crate::jar::get_tools_jar(class_path, output.host.platform());
        if class_path
            .split(delimiter)
            .any(|entry| !entry.is_empty() && Some(entry) != jar)
        {
            return Err("SANY's modules on a class path other than the tools jar".to_owned());
        }
    }
    let is_lint_code = |&(code, _): &(i32, &str)| code == RECORD_FIELD_NAME_CLASH as i32;
    if !(switches.suppressed.iter().all(is_lint_code)
        && switches.as_errors.iter().all(is_lint_code))
    {
        return Err("SANY's message codes of -suppressMessages or -messagesAsErrors other than its linter's".to_owned());
    }
    let lint_codes = LintCodes {
        is_suppressed: !switches.suppressed.is_empty(),
        is_elevated: !switches.as_errors.is_empty(),
    };
    // SANY prints a module's report as it goes, and stops at the first that fails; a decline of a
    // later module must not follow what it printed of the earlier ones.
    let mut out = String::new();
    let mut err = String::new();
    let mut status = 0;
    for name in &args[first..] {
        out.push_str(&format!("\n****** SANY2 {VERSION}\n\n"));
        match check_file(name, java, lint_codes, &switches, output)? {
            Checked::Missing(message) => {
                err.push_str(&message);
                out.push_str(&format!("Cannot find the specified file {name}.\n"));
                status = ERROR;
            }
            Checked::Report(text, file_status) => {
                out.push_str(&text);
                status = file_status;
            }
        }
        if status != 0 {
            break;
        }
    }
    let _ = write!(output.err, "{err}");
    let _ = write!(output.out, "{out}");
    Ok(status)
}

enum Checked {
    /// What SANY's resolver prints on stderr of a file it doesn't find.
    Missing(String),
    /// What SANY prints of the spec, and the exit status it ends with, 0 to go on to the next.
    Report(String, i32),
}

/// SANY's `parse` of the spec whose root module the file `name` holds: SANY looks for it, and for
/// each module it reads, in the working directory, then in TLA-Library's directories, then among
/// its standard modules (`SimpleFilenameToStream`).
fn check_file(
    name: &str,
    java: &Java,
    lint_codes: LintCodes,
    switches: &Switches,
    output: &Output<'_>,
) -> Result<Checked, String> {
    let host = output.host;
    let platform = host.platform();
    // FileUtil.createNamedInputStream drops an extension `.tla` in any case, and adds `.tla`.
    let is_tla = name.len() >= 4
        && name.is_char_boundary(name.len() - 4)
        && name[name.len() - 4..].eq_ignore_ascii_case(".tla");
    let file_name = format!(
        "{}.tla",
        if is_tla {
            &name[..name.len() - 4]
        } else {
            name
        }
    );
    let mut directories = vec![String::new()];
    directories.extend(java.libraries.iter().cloned());
    let found = if platform.is_absolute(&file_name) {
        Some(PathBuf::from(&file_name)).filter(|path| host.is_file(path))
    } else {
        directories
            .iter()
            .map(|directory| PathBuf::from(platform.join(directory, &file_name)))
            .find(|path| host.is_file(path))
    };
    let root = get_stem(platform.file_name(&file_name)).to_owned();
    // SANY looks among its standard modules by the whole name it was given, which a name with a
    // directory names none of.
    let is_standard =
        !platform.has_separator(name) && get_standard_module(&root, TlcVersion::Master).is_some();
    // SANY looks on the class path too, where the tools jar's manifest adds the CommunityModules.
    if found.is_none() && tla_front::report::COMMUNITY_MODULES.contains(&root.as_str()) {
        return Err("a module of the CommunityModules TLC's jar bundles".to_owned());
    }
    if found.is_none() && !is_standard {
        if platform.has_separator(name) {
            return Err("SANY's message for a missing file named with a directory".to_owned());
        }
        let message = get_missing_spec_message(host, &file_name, &java.libraries);
        return Ok(Checked::Missing(format!("{message}\n")));
    }
    let source = match &found {
        Some(path) => Some(
            host.read_text(path)
                .ok_or_else(|| "a root module whose file can't be read".to_owned())?,
        ),
        None => None,
    };
    let spec = found
        .clone()
        .unwrap_or_else(|| PathBuf::from(platform.join("", &file_name)));
    let files = Files {
        parent_runtime: host.modeled_parent_runtime(true),
        java_profile: java.origin_profile(None),
        spec: &spec,
        main_file: name,
        directories: &directories,
        temporary: java.temporary_directory.as_deref(),
        metadir: None,
        jar: java
            .class_path
            .as_deref()
            .and_then(|class_path| crate::jar::get_tools_jar(class_path, platform)),
        is_174: false,
        root_extendees: &[],
        appended: "",
        lint_codes,
    };
    let describe = host.get_file_describer(&files);
    let module_directories: Vec<&Path> = std::iter::once(Path::new("."))
        .chain(java.libraries.iter().map(Path::new))
        .collect();
    let unreadable = std::cell::Cell::new(false);
    let load_module = |module: &str| {
        host.load_module(&module_directories, module)
            .unwrap_or_else(|_| {
                unreadable.set(true);
                None
            })
            .map(|text| tla_front::report::end_lines_at_carriage_returns(&text).into_owned())
    };
    let phases = SanyPhases {
        is_analyzed: !switches.skips_semantic_analysis,
        is_level_checked: !switches.skips_level_checking,
        is_linted: !switches.skips_linting,
    };
    let options = ReportOptions {
        version: TlcVersion::Master,
        file_name: Some(name),
        load_module: &load_module,
        describe_file: &*describe,
        root_extendees: &[],
        is_xml_export: false,
        lint_codes,
        phases,
    };
    let sany = match &source {
        Some(source) => get_sany_text_of(
            &root,
            &tla_front::report::end_lines_at_carriage_returns(source),
            &options,
        ),
        None => get_standard_root_text(&root, &options).expect("a standard module"),
    }
    .map_err(|error| match error {
        FrontError::NotYet(reason) => format!("SANY's report of {reason}"),
        _ => "SANY's report, which tla-front doesn't write".to_owned(),
    })?;
    if unreadable.get() {
        return Err(
            "a module's file the front end can't read, such as a directory or text not in UTF-8"
                .to_owned(),
        );
    }
    // SANYmain0 prints the stack trace of an exception of SANY's semantic analysis.
    if sany.exception.is_some() {
        return Err("the stack trace SANY prints of its generator's exception".to_owned());
    }
    // SANY.parse ends a failed parse with SanyExitCode.ERROR, and the errors of its semantic
    // analysis or its linter with OK unless -error-codes asks for the level of the error.
    let status = if sany.is_parse_failed {
        ERROR
    } else if sany.is_failed && switches.has_error_codes {
        SEMANTIC_FAILURE
    } else {
        0
    };
    Ok(Checked::Report(sany.text, status))
}

#[cfg(test)]
mod tests {
    use super::split_java;

    #[test]
    fn splits_as_java_does() {
        assert_eq!(split_java("4802"), ["4802"]);
        assert_eq!(split_java("4802,"), ["4802"]);
        assert_eq!(split_java(",4802"), ["", "4802"]);
        assert_eq!(split_java(""), [""]);
        assert!(split_java(",").is_empty());
        assert!(split_java(",,").is_empty());
    }
}
