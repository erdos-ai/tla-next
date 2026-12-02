use super::*;
use prove_obligations::prep::methods::{Method, cli_method, parse_ocaml_float};

const USAGE: &str = "Usage: tlapm <options> FILE ...\noptions are:";
const OPTIONS: &str = include_str!("options.txt");
const METHOD_HELP: &str = include_str!("methods.txt");

pub(super) struct Parsed {
    pub(super) flatten_obligations: bool,
    pub(super) normalize: bool,
    pub(super) default_methods: Option<Vec<Method>>,
    pub(super) options: Vec<(String, Vec<String>)>,
    pub(super) positionals: Vec<String>,
    pub(super) error: Option<String>,
}

#[derive(Clone, Copy)]
enum Value {
    String,
    Integer,
    Float,
}

fn option_types(name: &str) -> Option<&'static [Value]> {
    use Value::*;
    Some(match name {
        "--help" | "-help" | "--version" | "--verbose" | "-v" | "--where" | "--config"
        | "--summary" | "--strict" | "--timing" | "-k" | "-N" | "-C" | "--fast-isabelle"
        | "--noflatten" | "--nonormal" | "--paranoid" | "--isaprove" | "--stdin"
        | "--prefer-stdlib" | "--noproving" | "--printallobs" | "--safefp" | "--nofp"
        | "--cleanfp" | "--fpp" => &[],
        "-I" | "-d" | "--method" | "--solver" | "--smt-logic" | "--debug" | "--parser"
        | "--module-jar" | "--fpdir" | "--printfp" | "--usefp" | "--cache-dir" => &[String],
        "--threads" | "--toolbox-vsn" | "--line" | "--wait" => &[Integer],
        "--toolbox" | "--nofpl" => &[Integer, Integer],
        "--stretch" => &[Float],
        "--erasefp" => &[String, String],
        _ => return None,
    })
}

fn read_option<'a>(
    arg: &str,
    remaining: &mut impl Iterator<Item = &'a String>,
) -> Result<(String, Vec<String>), String> {
    let (name, attached) = arg
        .split_once('=')
        .map_or((arg, None), |(key, value)| (key, Some(value)));
    let types = option_types(name).ok_or_else(|| format!("unknown option '{arg}'"))?;
    let wrong = |value: &str, expected: &str| {
        format!("wrong argument '{value}'; option '{arg}' expects {expected}")
    };
    if let Some(value) = attached
        && types.len() != 1
    {
        return Err(wrong(value, "no argument"));
    }
    let mut values = Vec::new();
    for kind in types {
        let value = attached
            .or_else(|| remaining.next().map(String::as_str))
            .ok_or_else(|| format!("option '{arg}' needs an argument"))?;
        match kind {
            Value::Integer if parse_int(value).is_none() => return Err(wrong(value, "an integer")),
            Value::Float if parse_ocaml_float(value).is_none() => {
                return Err(wrong(value, "a float"));
            }
            _ => values.push(value.to_owned()),
        }
    }
    Ok((name.to_owned(), values))
}

fn usage(io: &Io<'_>, message: &str, status: i32) -> i32 {
    io.err(format!("{message}\n{OPTIONS}"));
    status
}

fn bad(io: &Io<'_>, message: &str) -> i32 {
    io.err(format!("tlapm: {message}.\n{USAGE}\n{OPTIONS}\n"));
    2
}

pub(super) fn stdin_usage(io: &Io<'_>) -> i32 {
    usage(
        io,
        "Exactly 1 module has to be specified if TLAPM is invoked withthe --stdin option.",
        2,
    )
}

impl Parsed {
    pub(super) fn parse(args: &[String]) -> Parsed {
        let mut parsed = Parsed {
            flatten_obligations: true,
            normalize: true,
            default_methods: None,
            options: Vec::new(),
            positionals: Vec::new(),
            error: None,
        };
        let mut args = args.iter();
        while let Some(arg) = args.next() {
            if !arg.starts_with('-') {
                parsed.positionals.push(arg.clone());
                continue;
            }
            match read_option(arg, &mut args) {
                Ok(option) => parsed.options.push(option),
                Err(error) => {
                    parsed.error = Some(error);
                    break;
                }
            }
        }
        parsed
    }

    pub(super) fn apply(&mut self, io: &Io<'_>) -> Run<Option<i32>> {
        for (index, (name, values)) in self.options.iter().enumerate() {
            let before = &self.options[..index];
            match name.as_str() {
                "--help" | "-help" => return Ok(Some(usage(io, USAGE, 0))),
                "--version" => {
                    io.out(format!("{TLAPM_VERSION}\n"));
                    return Ok(Some(0));
                }
                "--where" => {
                    let directory = find_standard_library(io)?;
                    let status = i32::from(directory.is_none());
                    io.out(format!("{}\n", directory.as_deref().unwrap_or("N/A")));
                    return Ok(Some(status));
                }
                "-d" | "--fast-isabelle" | "--paranoid" | "--isaprove" | "--fpdir" => {
                    io.err(format!("Warning: {name} is deprecated (ignored)\n"));
                }
                "--threads" if parse_int(&values[0]).is_some_and(|n| n < 0) => {
                    return Ok(Some(bad(io, "--threads requires a positive argument")));
                }
                "--parser"
                    if !["tlapm", "sany"]
                        .iter()
                        .any(|parser| values[0].eq_ignore_ascii_case(parser)) =>
                {
                    return Ok(Some(bad(io, &format!("--parser: {}", values[0]))));
                }
                "--printfp" => return print_fingerprints(io, &values[0], before).map(Some),
                "--erasefp" => {
                    let path = &values[0];
                    let backend = &values[1];
                    if !io.exists(path) {
                        return Ok(Some(bad(io, &format!("File {path} does not exist."))));
                    }
                    if !matches!(backend.as_str(), "zenon" | "isabelle" | "cooper") {
                        return Ok(Some(bad(
                            io,
                            "Valid arguments for --erasefp are {zenon,isabelle,cooper}",
                        )));
                    }
                    return erase_fingerprints(io, path, backend, before).map(Some);
                }
                "--method" if values[0] == "help" => {
                    io.out(METHOD_HELP.to_owned());
                    return Ok(Some(0));
                }
                "--method" => match parse_methods(&values[0]) {
                    Ok(methods) => self.default_methods = Some(methods),
                    Err(MethodError::Eof) => {
                        return argument_failure(io, before, METHOD_EOF).map(Some);
                    }
                    Err(MethodError::Bad(error)) => {
                        return Ok(Some(bad(io, &format!("--method: {error}"))));
                    }
                },
                "-I" if values[0].is_empty() => {
                    return argument_failure(io, before, EMPTY_INCLUDE).map(Some);
                }
                "-I" if values[0].starts_with('+') && find_standard_library(io)?.is_none() => {
                    return argument_failure(io, before, MISSING_LIBRARY).map(Some);
                }
                "--debug" if values[0].split(',').any(str::is_empty) => {
                    return argument_failure(io, before, EMPTY_DEBUG).map(Some);
                }
                _ => {}
            }
        }
        if let Some(error) = &self.error {
            return Ok(Some(bad(io, error)));
        }
        for name in ["--config", "--verbose", "-v"] {
            if self.has(name) {
                return decline(format!("the tlapm option {name}"));
            }
        }
        if self.positionals.is_empty() {
            return Ok(Some(usage(
                io,
                &format!("Need at least one module file.\n\n{USAGE}"),
                2,
            )));
        }
        self.flatten_obligations =
            setting_enabled(io, &self.options, "--noflatten", "TLAPM_FLATTEN");
        self.normalize = setting_enabled(io, &self.options, "--nonormal", "TLAPM_NORMALIZE");
        Ok(None)
    }

    pub(super) fn check_run(&self) -> Run<()> {
        let sany = self
            .get("--parser")
            .is_some_and(|v| v[0].eq_ignore_ascii_case("sany"));
        for (name, _) in &self.options {
            let unsupported = match name.as_str() {
                "--timing" => true,
                "--debug" => self.active_debug_flag(),
                "-C" => !self.has("--summary"),
                "--parser" => sany,
                _ => false,
            };
            if unsupported {
                return decline(format!("the tlapm option {name}"));
            }
        }
        Ok(())
    }

    fn active_debug_flag(&self) -> bool {
        const FLAGS: &[&str] = &[
            "abs",
            "abstract1",
            "abstract2",
            "alldefs",
            "disable_arithmetic",
            "garish",
            "hidden",
            "inst",
            "ix",
            "leafproofs",
            "meth",
            "no_smt_set_extensionality",
            "noby",
            "noprinting",
            "notypes",
            "oldsmt",
            "oneline",
            "proof",
            "rep",
            "rw",
            "rw+",
            "rwsetext",
            "simpl",
            "simplify",
            "smarter_types",
            "tempfiles",
            "temporal",
            "trivial",
            "types0",
            "types1",
            "types2",
            "verbose",
            "verbose0",
            "verbose1",
            "verbose2",
            "verbose3",
            "verbose4",
        ];
        let mut flags = Vec::new();
        for (_, values) in self.options.iter().filter(|(name, _)| name == "--debug") {
            for flag in values[0].split(',') {
                if let Some(removed) = flag.strip_prefix('-') {
                    if let Some(i) = flags.iter().rposition(|&f| f == removed) {
                        flags.remove(i);
                    }
                } else if FLAGS.contains(&flag) {
                    flags.push(flag);
                }
            }
        }
        !flags.is_empty()
    }

    pub(super) fn has(&self, name: &str) -> bool {
        self.options.iter().any(|(option, _)| option == name)
    }

    pub(super) fn get(&self, name: &str) -> Option<&[String]> {
        self.options
            .iter()
            .rfind(|(option, _)| option == name)
            .map(|(_, values)| values.as_slice())
    }

    pub(super) fn get_integers(&self, name: &str) -> Option<Vec<i64>> {
        self.get(name).map(|values| {
            values
                .iter()
                .map(|value| parse_int(value).expect("validated integer"))
                .collect()
        })
    }
}

enum MethodError {
    Eof,
    Bad(String),
}

fn parse_methods(spec: &str) -> Result<Vec<Method>, MethodError> {
    spec.split(',')
        .map(|item| {
            let (name, timeout) = match item.split_once(':') {
                None => (item, None),
                Some((name, value)) => (name, Some(scan_timeout(value)?)),
            };
            cli_method(name, timeout)
                .ok_or_else(|| MethodError::Bad(format!("unknown method {}", quote_ocaml(name))))
        })
        .collect()
}

// Scanf's %f consumes a decimal prefix and leaves trailing input unread.
fn scan_timeout(value: &str) -> Result<f64, MethodError> {
    let bad = || MethodError::Bad("bad timeout specification: not a number".into());
    let digits = |c: char| c.is_ascii_digit() || c == '_';
    if value.is_empty() {
        return Err(MethodError::Eof);
    }
    let mut rest = value
        .strip_prefix(['+', '-'])
        .unwrap_or(value)
        .trim_start_matches(digits);
    if let Some(fraction) = rest.strip_prefix('.') {
        rest = if fraction.starts_with(|c: char| c.is_ascii_digit()) {
            fraction.trim_start_matches(digits)
        } else {
            fraction
        };
    }
    if let Some(exponent) = rest.strip_prefix(['e', 'E']) {
        let number = exponent.strip_prefix(['+', '-']).unwrap_or(exponent);
        let Some(first) = number.as_bytes().first() else {
            return Err(MethodError::Eof);
        };
        if !first.is_ascii_digit() {
            return Err(bad());
        }
        rest = number.trim_start_matches(digits);
    }
    parse_ocaml_float(&value[..value.len() - rest.len()]).ok_or_else(bad)
}

fn setting_enabled(
    io: &Io<'_>,
    options: &[(String, Vec<String>)],
    disable: &str,
    variable: &'static str,
) -> bool {
    !options.iter().any(|(name, _)| name == disable)
        && io
            .call(move |session| session.host().get_variable(variable))
            .is_none_or(|value| matches!(value.as_str(), "yes" | "true"))
}

pub(super) fn argument_failure(
    io: &Io<'_>,
    options: &[(String, Vec<String>)],
    error: &str,
) -> Run<i32> {
    io.err(format!(" tlapm ending abnormally with {error}\n"));
    if options
        .iter()
        .any(|(name, _)| matches!(name.as_str(), "--toolbox" | "--line" | "--toolbox-vsn"))
    {
        let (executable, library) =
            tlapm_installation(io)?.unwrap_or_else(|| ("tlapm".into(), None));
        let threads = options
            .iter()
            .rev()
            .find(|(name, _)| name == "--threads")
            .and_then(|(_, values)| parse_int(&values[0]))
            .unwrap_or_else(|| io.call(|session| session.host().online_processors()) as i64);
        let mut directories = include_directories(options, library.as_deref());
        directories.extend(library.iter().cloned());
        let library = library
            .as_deref()
            .map(quote_ocaml)
            .unwrap_or_else(|| "N/A".into());
        let search = if directories.is_empty() {
            String::from("<< >>")
        } else {
            format!("<< \"{}\" >>", directories.join("\"\n                , \""))
        };
        let flatten = setting_enabled(io, options, "--noflatten", "TLAPM_FLATTEN");
        let normalize = setting_enabled(io, options, "--nonormal", "TLAPM_NORMALIZE");
        let boolean = |value| if value { "TRUE" } else { "FALSE" };
        io.err(format!(
            "@!!BEGIN\n@!!type:error\n@!!url:http://tla.msr-inria.inria.fr/bugs\n\
             @!!msg:Oops, this seems to be a bug in TLAPM.\nPlease give feedback to developers.\n\n\n \
             {error}\nversion == \"{TLAPM_VERSION}\"\nbuilt_with == \"OCaml 5.5.2\"\n\
             tlapm_executable == \"{executable}\"\nmax_threads == {threads}\nlibrary_path == {library}\n\
             search_path == {search}\nflatten_obligations == {}\nnormalize == {}\n@!!END\n\n",
             boolean(flatten), boolean(normalize)
        ));
    }
    Ok(FAILURE_STATUS)
}

macro_rules! argument_trace {
    ($($frame:literal),+) => {
        concat!($($frame,)+
    "Called from Stdlib__Arg.parse_and_expand_argv_dynamic_aux.treat_action in file \"arg.ml\", line 194, characters 12-17\n",
    "Called from Stdlib__Arg.parse_and_expand_argv_dynamic_aux in file \"arg.ml\", line 266, characters 8-27\n",
    "Called from Tlapm_lib__Tlapm_args.parse_args in file \"src/tlapm_args.ml\", lines 64-65, characters 4-68\n",
    "Called from Tlapm_lib__Tlapm_args.init in file \"src/tlapm_args.ml\", line 267, characters 2-67\n",
    "Called from Tlapm_lib.init in file \"src/tlapm_lib.ml\", line 659, characters 13-59\n",
        )
    };
}

const EMPTY_INCLUDE: &str = argument_trace!(
    "Invalid_argument(\"index out of bounds\")\n",
    "Raised by primitive operation at Tlapm_lib__Params.add_search_dir in file \"src/params.ml\", line 307, characters 7-14\n"
);

const EMPTY_DEBUG: &str = argument_trace!(
    "Invalid_argument(\"index out of bounds\")\n",
    "Raised by primitive operation at Tlapm_lib__Tlapm_args.set_debug_flags.f in file \"src/tlapm_args.ml\", line 16, characters 10-17\n",
    "Called from Stdlib__List.iter in file \"list.ml\", line 114, characters 12-15\n"
);

const METHOD_EOF: &str = argument_trace!(
    "End_of_file\n",
    "Raised at Stdlib__Scanf.scanf_bad_input in file \"scanf.ml\", line 1126, characters 9-16\n",
    "Called from Tlapm_lib__Params.parse_default_methods.f in file \"src/params.ml\", line 394, characters 10-79\n",
    "Called from Stdlib__List.rev_map.rmap_f in file \"list.ml\", line 107, characters 22-25\n",
    "Called from Tlapm_lib__Ext.List.map in file \"src/util/ext.ml\", line 48, characters 22-37\n",
    "Called from Tlapm_lib__Params.set_default_method in file \"src/params.ml\", line 405, characters 20-47\n",
    "Called from Tlapm_lib__Tlapm_args.set_default_method in file \"src/tlapm_args.ml\", line 49, characters 6-29\n"
);

const MISSING_LIBRARY: &str = argument_trace!(
    "Failure(\"base stdlib path unknown\")\n",
    "Raised at Stdlib.failwith in file \"stdlib.ml\", line 29, characters 17-33\n",
    "Called from Tlapm_lib__Params.add_search_dir in file \"src/params.ml\", line 309, characters 14-49\n"
);

pub(super) use argument_trace;
