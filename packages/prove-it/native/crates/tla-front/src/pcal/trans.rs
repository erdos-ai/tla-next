//! `pcal.trans`, the translator's command line: the options `trans.parseAndProcessArguments`
//! reads from it, the module `trans.performTranslation` makes, with the translation between its
//! BEGIN TRANSLATION and END TRANSLATION lines and the checksums the first of them records, and
//! the .cfg file `trans.runMe` writes. It reads and writes no file itself.

use super::{
    PcalSession, TranslateFailure, find_algorithm, find_checksum_spans, find_token_pair,
    get_checksum, remove_tabs,
};

/// PcalParams.CfgFileDelimiter: the line of the .cfg file that ends what the translator wrote.
const CONFIG_DELIMITER: &str = "\\* Add statements after this line.";

const BEGIN_TRANSLATION: &str = "\\* BEGIN TRANSLATION";
const END_TRANSLATION: &str = "\\* END TRANSLATION";

/// What the command line asks of trans.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CommandLine {
    /// Translate the module of this file, named without its extension.
    Translate(String),
    /// Print help.txt.
    Help,
    /// An error, which the session's log holds.
    Error,
    NotNative(String),
}

/// A module trans translated: its lines, and whether a variable of its algorithm has no initial
/// value, for which the .cfg file declares defaultInitValue.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TranslatedModule {
    pub lines: Vec<String>,
    pub has_default_initialization: bool,
}

fn units(text: &str) -> Vec<u16> {
    text.encode_utf16().collect()
}

/// File.getPath: the name without the separators Java's File drops.
fn get_path(name: &str) -> String {
    let mut path = String::new();
    for char in name.chars() {
        if char != '/' || !path.ends_with('/') {
            path.push(char);
        }
    }
    if path.len() > 1 && path.ends_with('/') {
        path.pop();
    }
    path
}

impl PcalSession {
    /// PcalDebug.reportInfo.
    pub fn report_info(&mut self, text: &str) {
        self.log.push(text.to_owned());
    }

    /// PcalDebug.reportError of a message.
    pub fn report_failure(&mut self, message: &str) {
        self.report_unrecoverable_error(message);
    }

    /// Whether trans keeps the module it read in a .old file.
    pub fn keeps_old(&self) -> bool {
        !self.params.no_old
    }

    /// Whether trans writes its files with Unix line ends whatever the platform's are.
    pub fn uses_unix_eol(&self) -> bool {
        self.params.unix_eol
    }

    /// Whether trans writes the .cfg file.
    pub fn writes_config(&self) -> bool {
        !self.params.no_cfg
    }

    /// trans.parseAndProcessArguments for the command line, whose last argument names the file.
    pub fn read_command_line(&mut self, args: &[String]) -> CommandLine {
        let Some((file, options)) = args.split_last() else {
            self.report_command_line_error("No arguments specified");
            return CommandLine::Error;
        };
        if file.starts_with('-') {
            return CommandLine::Help;
        }
        let not_native = |what: &str| CommandLine::NotNative(format!("pcal.trans's {what}"));
        let mut is_first = false;
        let mut is_explicit_nof = false;
        let mut index = 0;
        while index < options.len() {
            let option = options[index].as_str();
            let argument = options.get(index + 1);
            index += 1;
            match option {
                "-help" => return CommandLine::Help,
                "-writeAST" => return not_native("-writeAST, which writes AST.tla"),
                "-spec" | "-myspec" | "-spec2" | "-myspec2" => {
                    return not_native(&format!("{option}, which translates by running TLC"));
                }
                "-debug" => {}
                "-unixEOL" => self.params.unix_eol = true,
                "-termination" => self.params.check_termination = true,
                "-noold" => self.params.no_old = true,
                "-nocfg" => self.params.no_cfg = true,
                "-noDoneDisjunct" => self.params.no_done_disjunct = true,
                "-wf" | "-sf" | "-wfNext" | "-nof" => {
                    if !self.set_fairness(&option[1..], &mut is_first) {
                        return CommandLine::Error;
                    }
                    is_explicit_nof |= option == "-nof";
                }
                "-label" => self.params.label_flag = true,
                "-reportLabels" => {
                    return not_native("-reportLabels, which prints the labels it adds");
                }
                "-labelRoot" => {
                    let Some(argument) = argument else {
                        self.report_command_line_error(
                            "Label root must follow `-labelRoot' option",
                        );
                        return CommandLine::Error;
                    };
                    if !self.set_label_root(argument) {
                        return CommandLine::Error;
                    }
                    index += 1;
                }
                "-version" => {
                    let Some(argument) = argument else {
                        self.report_command_line_error(
                            "Version number must follow `-version' option",
                        );
                        return CommandLine::Error;
                    };
                    if !self.set_version(argument) {
                        return CommandLine::Error;
                    }
                    index += 1;
                }
                "-lineWidth" => {
                    if !self.set_line_width(argument) {
                        return CommandLine::Error;
                    }
                    index += 1;
                }
                _ => {
                    self.report_command_line_error(&format!(
                        "Unknown command-line option: {option}"
                    ));
                    return CommandLine::Error;
                }
            }
        }
        if self.params.check_termination
            && self.params.fairness_option.is_empty()
            && !is_explicit_nof
        {
            self.params.fairness_option = "wf".to_owned();
        }
        let has_other_extension = |name: &str| {
            name.rfind('.')
                .is_some_and(|dot| !name[dot..].eq_ignore_ascii_case(".tla"))
        };
        let path = get_path(file);
        let name = path.rsplit('/').next().unwrap_or("");
        if file.rfind('.').is_some_and(|dot| &file[dot..] != ".tla") || has_other_extension(name) {
            self.report_command_line_error("Input file has extension other than tla");
            return CommandLine::Error;
        }
        let input = match name.rfind('.') {
            Some(dot) => &path[..path.len() - name.len() + dot],
            None => path.as_str(),
        };
        CommandLine::Translate(input.to_owned())
    }

    /// trans.performTranslation: the module whose lines are given with the translation of its
    /// algorithm in place of the one it holds, between the BEGIN TRANSLATION and END TRANSLATION
    /// lines, which it adds after the comment that holds the algorithm where the module has
    /// none. The log holds what it prints.
    pub fn translate_module(
        &mut self,
        specification_text: &[&str],
    ) -> Result<TranslatedModule, TranslateFailure> {
        let mut lines = remove_tabs(specification_text);
        let mut output: Vec<String> = specification_text
            .iter()
            .map(|line| (*line).to_owned())
            .collect();
        self.find_options(&lines);
        if self.params.spec_option || self.params.myspec_option {
            return Err(TranslateFailure::NotNative(
                "pcal.trans's -spec and -myspec, which translate by running TLC".to_owned(),
            ));
        }
        let found = find_token_pair(&lines, 0, "BEGIN", "TRANSLATION");
        let mut translation_line = usize::try_from(found).ok();
        if let Some(begin) = translation_line {
            let end = find_token_pair(&lines, found + 1, "END", "TRANSLATION");
            let Ok(end) = usize::try_from(end) else {
                self.report_failure("No line containing `END TRANSLATION");
                return Err(TranslateFailure::Error);
            };
            lines.drain(begin + 1..end);
            output.drain(begin + 1..end);
        }
        let Some(start) = find_algorithm(&lines) else {
            self.report_failure("Beginning of algorithm string --algorithm not found.");
            return Err(TranslateFailure::Error);
        };
        let translation_line = match translation_line.take() {
            Some(line) => line,
            None => {
                let Some((line, column)) = find_comment_end(&lines, start.line, start.column)
                else {
                    self.report_failure("Algorithm not in properly terminated comment");
                    return Err(TranslateFailure::Error);
                };
                let rest = String::from_utf16_lossy(&lines[line][column..]);
                // String.trim drops every character up to the space.
                let rest = rest.trim_matches(|char: char| char <= ' ');
                if !rest.is_empty() && !rest.starts_with("\\*") {
                    self.report_failure(
                        "Text on same line following `*)' that ends the \n   comment containing the algorithm.",
                    );
                    return Err(TranslateFailure::Error);
                }
                output.insert(
                    line + 1,
                    format!(
                        "{BEGIN_TRANSLATION} (chksum(pcal) = \"ffffffff\" /\\ chksum(tla) = \"ffffffff\")"
                    ),
                );
                lines.insert(line + 1, units(BEGIN_TRANSLATION));
                output.insert(line + 2, format!("{END_TRANSLATION} "));
                lines.insert(line + 2, units(END_TRANSLATION));
                line + 1
            }
        };
        let translated = self.translate_at(lines, &start)?;
        // The translator records no checksum on a BEGIN TRANSLATION line that holds none.
        let first: Vec<char> = output[translation_line].chars().collect();
        if let Some((pcal, tla)) = find_checksum_spans(&first) {
            let mut line = first.clone();
            let mut replace = |span: Option<(usize, usize)>, text: &str| {
                if let Some((from, to)) = span {
                    line.splice(from..to, get_checksum(text).chars());
                }
            };
            replace(tla, &translated.lines.concat());
            replace(pcal, &translated.algorithm_text);
            output[translation_line] = line.into_iter().collect();
        }
        output.splice(translation_line + 1..translation_line + 1, translated.lines);
        self.report_info("Translation completed.");
        Ok(TranslatedModule {
            lines: output,
            has_default_initialization: translated.has_default_initialization,
        })
    }

    /// The .cfg file trans.runMe writes over the one whose lines are given: what follows its
    /// delimiter line, after the statements the translation needs. It keeps a SPECIFICATION
    /// statement the file has, which the log then says.
    pub fn update_config(
        &mut self,
        input_file: &str,
        existing: Option<Vec<String>>,
        has_default_initialization: bool,
    ) -> Vec<String> {
        let mut config = existing.unwrap_or_else(|| vec![CONFIG_DELIMITER.to_owned()]);
        match config
            .iter()
            .position(|line| line.contains(CONFIG_DELIMITER))
        {
            Some(delimiter) => {
                config.drain(..delimiter);
            }
            None => config.insert(0, CONFIG_DELIMITER.to_owned()),
        }
        if has_default_initialization {
            config.insert(0, "CONSTANT defaultInitValue = defaultInitValue".to_owned());
        }
        if self.params.check_termination {
            config.insert(0, "PROPERTY Termination".to_owned());
        }
        let has_specification = config.iter().any(|line| {
            line.find("SPECIFICATION")
                .is_some_and(|statement| line.find("\\*").is_none_or(|comment| comment > statement))
        });
        if has_specification {
            self.report_info(&format!(
                "File {input_file}.cfg already contains SPECIFICATION statement,\n   so new one not written."
            ));
        } else {
            config.insert(0, "SPECIFICATION Spec".to_owned());
        }
        config
    }
}

/// Where the comment that holds the algorithm ends, just past its "*)": the line and the column.
fn find_comment_end(
    lines: &[Vec<u16>],
    start_line: usize,
    start_column: usize,
) -> Option<(usize, usize)> {
    let (open, star, close) = (u16::from(b'('), u16::from(b'*'), u16::from(b')'));
    let mut depth = 1;
    let mut column = start_column;
    for (index, line) in lines.iter().enumerate().skip(start_line) {
        while column + 1 < line.len() {
            let pair = (line[column], line[column + 1]);
            if pair == (open, star) {
                depth += 1;
                column += 2;
            } else if pair == (star, close) {
                depth -= 1;
                column += 2;
                if depth == 0 {
                    return Some((index, column));
                }
            } else {
                column += 1;
            }
        }
        column = 0;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_the_input_file_as_trans_does() {
        let read = |name: &str| PcalSession::new().read_command_line(&[name.to_owned()]);
        assert_eq!(read("A"), CommandLine::Translate("A".to_owned()));
        assert_eq!(read("d//A.tla"), CommandLine::Translate("d/A".to_owned()));
        assert_eq!(read("A.TLA"), CommandLine::Error);
        assert_eq!(read("d.x/A"), CommandLine::Error);
        assert_eq!(read("-x"), CommandLine::Help);
    }
}
