use std::borrow::Cow;
use std::path::{MAIN_SEPARATOR, Path};
use std::process::{Command, Stdio};
use std::time::Instant;

use crate::Output;
use crate::check::not_native;

const VERSION: &str = "tla2tex.TLA Version 1.0 created  12 Apr 2013";

fn remove_extension(name: &str) -> &str {
    name.split_once('.').map_or(name, |(stem, _)| stem)
}

fn tla_extension(name: &str) -> String {
    if name.contains('.') {
        name.into()
    } else {
        format!("{name}.tla")
    }
}

// Java's decimal parsers use Character.digit(char, 10) on individual UTF-16 units.
// Misc.stringToFloat truncates to 18 of those units before parsing the result.
fn decimal_argument(text: &str) -> Cow<'_, str> {
    const ZEROES: &[u16] = &[
        0x0660, 0x06f0, 0x07c0, 0x0966, 0x09e6, 0x0a66, 0x0ae6, 0x0b66, 0x0be6, 0x0c66, 0x0ce6,
        0x0d66, 0x0de6, 0x0e50, 0x0ed0, 0x0f20, 0x1040, 0x1090, 0x17e0, 0x1810, 0x1946, 0x19d0,
        0x1a80, 0x1a90, 0x1b50, 0x1bb0, 0x1c40, 0x1c50, 0xa620, 0xa8d0, 0xa900, 0xa9d0, 0xa9f0,
        0xaa50, 0xabf0, 0xff10,
    ];
    if text.is_ascii() {
        return Cow::Borrowed(text);
    }
    Cow::Owned(
        text.encode_utf16()
            .map(|unit| {
                if unit < 128 {
                    return char::from(unit as u8);
                }
                let end = ZEROES.partition_point(|zero| *zero <= unit);
                match ZEROES[..end].last().map(|zero| unit - zero) {
                    Some(digit @ 0..=9) => char::from(b'0' + digit as u8),
                    _ => '?',
                }
            })
            .collect(),
    )
}

#[derive(Default)]
struct Arguments {
    options: tla_tex::Options,
    input: String,
    out: String,
    align: String,
    tla_out: Option<String>,
    latex: String,
    ps_command: String,
    postscript: bool,
    extension: String,
    metadir: String,
    debug: bool,
}

enum ArgumentExit {
    Message(&'static str),
    Error {
        message: String,
        line: u16,
        integer: bool,
    },
    MissingIndex(usize),
    EmptyGray {
        point: bool,
    },
}

impl ArgumentExit {
    // The call sites in TLA.GetArguments appear in its uncaught exception's stack trace.
    fn error(message: impl Into<String>, line: u16) -> Self {
        Self::Error {
            message: message.into(),
            line,
            integer: false,
        }
    }

    fn report(self, output: &mut Output<'_>) -> i32 {
        let help = "Use -help option for more information.";
        match self {
            Self::Message(text) => {
                let _ = write!(output.out, "{text}");
                return 0;
            }
            Self::Error {
                message,
                line,
                integer,
            } => {
                let message = format!("TLATeX command-line error: {message}.");
                let _ = writeln!(output.out, "{message}\n{help}");
                let _ = writeln!(
                    output.err,
                    "Exception in thread \"main\" tla2tex.TLA2TexException: {message}{help}\n\tat tla2tex.TLA.CommandLineError(TLA.java:760)"
                );
                if integer {
                    let _ = writeln!(output.err, "\tat tla2tex.TLA.GetIntArg(TLA.java:696)");
                }
                let _ = writeln!(output.err, "\tat tla2tex.TLA.GetArguments(TLA.java:{line})");
            }
            Self::MissingIndex(i) => {
                let _ = writeln!(
                    output.err,
                    "Exception in thread \"main\" java.lang.ArrayIndexOutOfBoundsException: Index {i} out of bounds for length {i}\n\tat tla2tex.TLA.GetArguments(TLA.java:638)"
                );
            }
            Self::EmptyGray { point } => {
                let (value, line) = if point {
                    ("the string \".\"", 76)
                } else {
                    ("empty string", 60)
                };
                let _ = writeln!(
                    output.out,
                    "\nYou have discovered a bug in TLATeX.\nSend the following information and the\ninput file to the current maintainer(s).\n\n -- Failure of assertion: stringToFloat called with {value}.\n"
                );
                let _ = writeln!(
                    output.err,
                    "Exception in thread \"main\" java.lang.Error\n\tat tla2tex.Debug.ReportBug(Debug.java:54)\n\tat tla2tex.Debug.Assert(Debug.java:40)\n\tat tla2tex.Misc.stringToFloat(Misc.java:{line})\n\tat tla2tex.TLA.GetArguments(TLA.java:369)"
                );
            }
        }
        let _ = writeln!(
            output.err,
            "\tat tla2tex.TLA.runTranslation(TLA.java:163)\n\tat tla2tex.TLA.main(TLA.java:150)"
        );
        1
    }
}

impl Arguments {
    fn parse(args: &[String], directory: &Path) -> Result<Self, ArgumentExit> {
        let mut result = Self {
            latex: "latex".into(),
            ps_command: "dvips".into(),
            extension: "dvi".into(),
            ..Self::default()
        };
        let Some(last) = args.last() else {
            return Err(ArgumentExit::error("No arguments specified", 329));
        };
        let max = if last.starts_with('-') {
            args.len()
        } else {
            args.len() - 1
        };
        let (mut out, mut align) = (None, None);
        let mut nops = false;
        let mut i = 0;
        while i < max {
            let option = args[i].as_str();
            i += 1;
            let mut value = |line| {
                let word = args
                    .get(i)
                    .ok_or_else(|| ArgumentExit::error("No input file specified", line))?;
                i += 1;
                Ok(word.as_str())
            };
            match option {
                "-help" => return Err(ArgumentExit::Message(include_str!("tla2tex_help.txt"))),
                "-info" => return Err(ArgumentExit::Message(include_str!("tla2tex_info.txt"))),
                "-debug" => result.debug = true,
                "-tlaComment" => result.options.tla_comments = true,
                "-shade" => result.options.shading = true,
                "-noPcalShade" => {}
                "-noProlog" => result.options.print_prolog = false,
                "-noEpilog" => result.options.print_epilog = false,
                "-number" => result.options.line_numbers = true,
                "-ps" => result.postscript = true,
                "-nops" => nops = true,
                "-psCommand" => result.ps_command = value(393)?.into(),
                "-latexCommand" => result.latex = value(402)?.into(),
                "-latexOutputExt" => result.extension = value(612)?.into(),
                "-grayLevel" => {
                    let gray = value(364)?;
                    if gray.is_empty() || gray == "." {
                        return Err(ArgumentExit::EmptyGray { point: gray == "." });
                    }
                    let level = tla_tex::parse_float(&decimal_argument(gray)).ok_or_else(|| {
                        ArgumentExit::error(format!("Bad -grayLevel value {gray}"), 372)
                    })?;
                    if !level.is_nan() && !(0.0..=1.0).contains(&level) {
                        return Err(ArgumentExit::error(
                            format!(
                                "-grayLevel value should be between 0 and 1, not {}",
                                tla_tex::float_to_string(level, 3)
                            ),
                            379,
                        ));
                    }
                    result.options.gray_level = level;
                }
                "-style" => {
                    let style = value(514)?;
                    let stem = remove_extension(style);
                    let suffix = style
                        .find(".sty")
                        .map(|i| style[..i].encode_utf16().count() as isize)
                        .unwrap_or(-1);
                    if stem != style && suffix != style.encode_utf16().count() as isize - 4 {
                        return Err(ArgumentExit::error(
                            "-style file must have extension `.sty'",
                            521,
                        ));
                    }
                    result.options.user_style = (!stem.is_empty()).then(|| stem.into());
                }
                "-out" | "-alignOut" | "-tlaOut" => {
                    let (line, invalid) = match option {
                        "-out" => (415, 421),
                        "-alignOut" => (458, 464),
                        _ => (435, 445),
                    };
                    let name = value(line)?;
                    let name = if option == "-tlaOut" {
                        tla_extension(name)
                    } else {
                        remove_extension(name).into()
                    };
                    if name.contains([':', '/', '\\']) {
                        return Err(ArgumentExit::error(
                            format!(
                                "{option} file contains a path specifier.\nIt must be a file in the current directory."
                            ),
                            invalid,
                        ));
                    }
                    match option {
                        "-out" => out = Some(name),
                        "-alignOut" => align = Some(name),
                        _ => result.tla_out = Some(name),
                    }
                }
                "-ptSize" | "-textwidth" | "-textheight" | "-hoffset" | "-voffset" => {
                    let (field, range, line) = match option {
                        "-ptSize" => (&mut result.options.pt_size, 10..=12, 528),
                        "-textwidth" => (&mut result.options.text_width, 100..=1000, 542),
                        "-textheight" => (&mut result.options.text_height, 75..=1500, 556),
                        "-hoffset" => (&mut result.options.h_offset, -250..=250, 570),
                        _ => (&mut result.options.v_offset, -250..=250, 584),
                    };
                    let value = value(line)?;
                    let number =
                        decimal_argument(value)
                            .parse()
                            .map_err(|_| ArgumentExit::Error {
                                message: format!("{option} option must specify an integer value"),
                                line: line + 3,
                                integer: true,
                            })?;
                    if !range.contains(&number) {
                        let message = if option == "-ptSize" {
                            "-ptSize option must be 10, 11, or 12".into()
                        } else {
                            format!("{option} value of {number} points is implausible")
                        };
                        return Err(ArgumentExit::error(message, line + 6));
                    }
                    *field = number;
                }
                "-metadir" => {
                    let path = value(598)?;
                    if path.is_empty() || !directory.join(path).exists() {
                        return Err(ArgumentExit::error(
                            format!("Specified metdir {path} does not exist."),
                            604,
                        ));
                    }
                    result.metadir = path.into();
                }
                _ => {
                    return Err(ArgumentExit::error(
                        format!("Unknown option: {option}"),
                        618,
                    ));
                }
            }
        }
        if i > max {
            return Err(ArgumentExit::error("No input file specified", 630));
        }
        let input = args.get(max).ok_or(ArgumentExit::MissingIndex(max))?;
        result.input = tla_extension(input);
        if result.tla_out.as_ref() == Some(&result.input) {
            return Err(ArgumentExit::error(
                "\n  -tlaOut file the same as the tla input file.\n  This would overwrite your input file, so I won't do it",
                652,
            ));
        }
        result.out = out.unwrap_or_else(|| {
            let name = result
                .input
                .rsplit([':', '/', '\\'])
                .next()
                .unwrap_or_default();
            remove_extension(name).into()
        });
        result.align = align.unwrap_or_else(|| result.out.clone());
        result.postscript |= result.options.shading && !nops;
        Ok(result)
    }

    fn look(&self, output: &mut Output<'_>, name: &str) {
        if self.metadir.is_empty() {
            let _ = writeln!(output.out, "looking for file: {name}");
        } else {
            let _ = writeln!(
                output.out,
                "looking for file: {}{MAIN_SEPARATOR}{name}",
                self.metadir
            );
        }
    }
}

pub fn run(args: &[String], output: &mut Output<'_>) -> i32 {
    let start = Instant::now();
    let _ = writeln!(output.out, "{VERSION}");
    let directory = output.host.current_dir();
    let args = match Arguments::parse(args, &directory) {
        Ok(args) => args,
        Err(exit) => return exit.report(output),
    };
    match translate(args, &directory, output, start) {
        Ok(()) => 0,
        Err(TranslationError::Decline(reason)) => not_native(output, &reason),
        Err(TranslationError::Unrecoverable {
            message,
            caller,
            line,
        }) => {
            let _ = writeln!(
                output.out,
                "\nTLATeX unrecoverable error:\n\n -- {message}.\n"
            );
            let _ = writeln!(
                output.err,
                "Exception in thread \"main\" tla2tex.TLA2TexException: TLATeX unrecoverable error: -- {message}.\n\tat tla2tex.Debug.ReportError(Debug.java:26)"
            );
            if let Some(frame) = caller {
                let _ = writeln!(output.err, "\tat tla2tex.{frame}");
            }
            let _ = writeln!(
                output.err,
                "\tat tla2tex.TLA.runTranslation(TLA.java:{line})\n\tat tla2tex.TLA.main(TLA.java:150)"
            );
            1
        }
    }
}

enum TranslationError {
    Decline(String),
    Unrecoverable {
        message: String,
        caller: Option<&'static str>,
        line: u16,
    },
}

impl From<String> for TranslationError {
    fn from(reason: String) -> Self {
        Self::Decline(reason)
    }
}

fn elapsed(start: Instant) -> String {
    tla_tex::float_to_string(start.elapsed().as_millis() as f32 / 1000.0, 2)
}

fn phase<T>(
    debug: bool,
    name: &str,
    output: &mut Output<'_>,
    f: impl FnOnce(&mut Output<'_>) -> Result<T, TranslationError>,
) -> Result<T, TranslationError> {
    let start = Instant::now();
    if debug {
        let _ = writeln!(output.out, "Starting {name}");
    }
    let result = f(output)?;
    if debug {
        let _ = writeln!(output.out, "{name} finished in {} seconds", elapsed(start));
    }
    Ok(result)
}

fn translate(
    mut args: Arguments,
    directory: &Path,
    output: &mut Output<'_>,
    start: Instant,
) -> Result<(), TranslationError> {
    if !output.host.is_file_system() {
        return Err(TranslationError::Decline(
            "TLATeX without a file system".into(),
        ));
    }
    phase(args.debug, "BuiltInSymbols.Initialize", output, |_| Ok(()))?;
    let bytes = output
        .host
        .read_bytes(&directory.join(&args.input))
        .ok_or_else(|| TranslationError::Unrecoverable {
            message: format!("Input file {} not found.", args.input),
            caller: Some("FileCharReader.<init>(FileCharReader.java:35)"),
            line: 175,
        })?;
    let text = String::from_utf8_lossy(&bytes);
    let mut previous = None;
    let mut start_phase = |name: Option<&'static str>| {
        if !args.debug {
            return;
        }
        if let Some((last, time)) = previous.take() {
            let _ = writeln!(output.out, "{last} finished in {} seconds", elapsed(time));
        }
        if let Some(next) = name {
            let _ = writeln!(output.out, "Starting {next}");
            previous = Some((next, Instant::now()));
        }
    };
    let mut module =
        tla_tex::parse_with_progress(&text, std::mem::take(&mut args.options), |name| {
            start_phase(Some(name))
        })
        .map_err(|error| match error {
            tla_tex::ParseError::NotYet(reason) => TranslationError::Decline(reason.0),
            tla_tex::ParseError::UnexpectedEof { message, frame } => {
                TranslationError::Unrecoverable {
                    message: message.into(),
                    caller: Some(frame),
                    line: 177,
                }
            }
        })?;
    start_phase(None);
    let tex_dir = directory.join(&args.metadir);
    if let Some(name) = &args.tla_out {
        write(
            output,
            &directory.join(name),
            tla_tex::tla_file(&module).as_bytes(),
        )?;
        let _ = writeln!(output.out, "Wrote -tlaOut file {name}");
    }
    phase(
        args.debug,
        "LaTeXOutput.WriteAlignmentFile",
        output,
        |output| {
            args.look(output, &args.align);
            write(
                output,
                &tex_dir.join(format!("{}.tex", args.align)),
                tla_tex::alignment_file(&module).as_bytes(),
            )
        },
    )?;
    phase(args.debug, "LaTeXOutput.RunLaTeX", output, |_| {
        run_latex(&tex_dir, &args, &args.align)
    })?;
    phase(args.debug, "LaTeXOutput.SetDimensions", output, |output| {
        let name = format!("{}.log", args.align);
        args.look(output, &name);
        let log = std::fs::read(tex_dir.join(&name)).map_err(|error| {
            let (message, frame) = if matches!(
                error.kind(),
                std::io::ErrorKind::NotFound
                    | std::io::ErrorKind::PermissionDenied
                    | std::io::ErrorKind::IsADirectory
            ) {
                (
                    "Could not read file ",
                    "LaTeXOutput.SetDimensions(LaTeXOutput.java:506)",
                )
            } else {
                (
                    "Error reading file: ",
                    "LaTeXOutput.SetDimensions(LaTeXOutput.java:535)",
                )
            };
            TranslationError::Unrecoverable {
                message: format!("{message}{name}\n    written by LaTeX"),
                caller: Some(frame),
                line: 250,
            }
        })?;
        tla_tex::set_dimensions(&mut module, &String::from_utf8_lossy(&log)).map_err(|e| e.0.into())
    })?;
    phase(args.debug, "LaTeXOutput.WriteLaTeXFile", output, |output| {
        args.look(output, &args.out);
        write(
            output,
            &tex_dir.join(format!("{}.tex", args.out)),
            tla_tex::latex_file(&module).as_bytes(),
        )
    })?;
    phase(args.debug, "LaTeXOutput.RunLaTeX", output, |_| {
        run_latex(&tex_dir, &args, &args.out)
    })?;
    let name = format!("{}.{}", args.out, args.extension);
    let from = if args.metadir.is_empty() {
        String::new()
    } else {
        format!(", from {}", args.metadir)
    };
    let _ = writeln!(
        output.out,
        "TLATeX {} output written on {name}{from}.",
        args.extension
    );
    if args.postscript {
        phase(args.debug, "MakePSFile", output, |_| {
            keep(&tex_dir.join(format!("{}.ps", args.out)))?;
            execute(&tex_dir, &format!("{} {}.dvi", args.ps_command, args.out))
        })?;
        let _ = writeln!(
            output.out,
            "TLATeX Postscript (or pdf) output written on {}.ps (or {}.pdf).",
            args.out, args.out
        );
    }
    if !args.metadir.is_empty() {
        args.look(output, &name);
        let base = args
            .input
            .len()
            .checked_sub(3)
            .and_then(|end| args.input.get(..end))
            .ok_or_else(|| {
                TranslationError::Decline("TLATeX's output path for the module".into())
            })?;
        let bytes = std::fs::read(tex_dir.join(&name)).map_err(|error| {
            if error.kind() == std::io::ErrorKind::NotFound {
                let source = Path::new(&args.metadir).join(&name);
                TranslationError::Unrecoverable {
                    message: format!(
                        "Trying to copy output from metadir produced the error:\n{}",
                        source.display()
                    ),
                    caller: None,
                    line: 292,
                }
            } else {
                TranslationError::Decline(format!("TLATeX's error copying {name}: {error}"))
            }
        })?;
        write(
            output,
            &directory.join(format!("{base}{}", args.extension)),
            &bytes,
        )?;
    }
    let _ = writeln!(
        output.out,
        "Total execution time: {} seconds",
        elapsed(start)
    );
    Ok(())
}

fn keep(path: &Path) -> Result<(), String> {
    tla_values::written::keep_file(path)
        .map_err(|error| format!("TLATeX's output {}: {error}", path.display()))
}

fn write(output: &Output<'_>, path: &Path, bytes: &[u8]) -> Result<(), TranslationError> {
    keep(path)?;
    if output.host.write_file(path, bytes, false) {
        Ok(())
    } else {
        Err(TranslationError::Decline(format!(
            "TLATeX's error writing {}",
            path.display()
        )))
    }
}

fn run_latex(directory: &Path, args: &Arguments, name: &str) -> Result<(), TranslationError> {
    for ext in ["log", "aux", "dvi", "pdf", &args.extension] {
        keep(&directory.join(format!("{name}.{ext}")))?;
    }
    execute(directory, &format!("{} {name}.tex", args.latex))
}

fn execute(directory: &Path, cmd: &str) -> Result<(), TranslationError> {
    // Runtime.exec(String) uses StringTokenizer's default delimiters and launches directly.
    let mut parts = cmd
        .split([' ', '\t', '\r', '\n', '\x0c'])
        .filter(|s| !s.is_empty());
    let program = parts
        .next()
        .ok_or_else(|| TranslationError::Decline("TLATeX's empty command".into()))?;
    Command::new(program)
        .args(parts)
        .current_dir(directory)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .map(|_| ())
        .map_err(|error| {
            TranslationError::Decline(format!("TLATeX's error running {program}: {error}"))
        })
}
