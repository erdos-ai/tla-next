//! `prove-it tla2tex.TLA <Module>`: TLATeX of the TLA+ tools, which typesets a module as LaTeX
//! (`tla_tex`). Like TLATeX it runs `latex` twice in the current directory: once on the alignment
//! file, whose log measures where the aligned tokens sit, and once on the typeset module.
//!
//! Only the default options are ported. TLATeX writes the alignment file under the output's name,
//! so the log of the first run is read before the second overwrites it.

use std::path::Path;
use std::time::Instant;

use crate::Output;
use crate::check::not_native;

const VERSION: &str = "tla2tex.TLA Version 1.0 created  12 Apr 2013";

/// `TLA.RemovePathPrefix`: the name after the last `:`, `/` and `\`.
fn remove_path_prefix(name: &str) -> &str {
    let mut result = name;
    for separator in [':', '/', '\\'] {
        if let Some(index) = result.rfind(separator) {
            result = &result[index + 1..];
        }
    }
    result
}

/// `TLA.RemoveExtension`: the name before its first `.`.
fn remove_extension(name: &str) -> &str {
    name.split_once('.').map_or(name, |(stem, _)| stem)
}

/// Runs TLATeX with the arguments after its class name.
pub fn run(args: &[String], output: &mut Output<'_>) -> i32 {
    match run_native(args, output) {
        Ok(code) => code,
        Err(reason) => not_native(output, &reason),
    }
}

fn run_native(args: &[String], output: &mut Output<'_>) -> Result<i32, String> {
    let start = Instant::now();
    let [input] = args else {
        return Err("TLATeX's options".into());
    };
    if input.starts_with('-') {
        return Err("TLATeX's options".into());
    }
    if !output.host.is_file_system() {
        return Err("TLATeX without a file system".into());
    }
    let input_file = if input.contains('.') {
        input.clone()
    } else {
        format!("{input}.tla")
    };
    let directory = output.host.current_dir();
    let Some(text) = output.host.read_text(&directory.join(&input_file)) else {
        return Err(format!("TLATeX's error for the input file {input_file}"));
    };
    let mut module = tla_tex::parse(&text, tla_tex::Options::default())
        .map_err(|tla_tex::NotYet(reason)| reason)?;
    let name = remove_extension(remove_path_prefix(&input_file)).to_owned();
    let tex = format!("{name}.tex");

    let _ = writeln!(output.out, "{VERSION}");
    let _ = writeln!(output.out, "looking for file: {name}");
    write(
        output,
        &directory.join(&tex),
        &tla_tex::alignment_file(&module),
    )?;
    run_latex(&directory, &tex)?;
    let _ = writeln!(output.out, "looking for file: {name}.log");
    let log = std::fs::read(directory.join(format!("{name}.log")))
        .map_err(|error| format!("LaTeX's log of the alignment file: {error}"))?;
    tla_tex::set_dimensions(&mut module, &String::from_utf8_lossy(&log))
        .map_err(|tla_tex::NotYet(reason)| reason)?;
    let _ = writeln!(output.out, "looking for file: {name}");
    write(output, &directory.join(&tex), &tla_tex::latex_file(&module))?;
    run_latex(&directory, &tex)?;
    let _ = writeln!(output.out, "TLATeX dvi output written on {name}.dvi.");
    let seconds = start.elapsed().as_millis() as f32 / 1000.0;
    let _ = writeln!(
        output.out,
        "Total execution time: {} seconds",
        tla_tex::float_to_string(seconds, 2)
    );
    Ok(0)
}

fn write(output: &mut Output<'_>, path: &Path, text: &str) -> Result<(), String> {
    if output.host.write_file(path, text.as_bytes(), false) {
        Ok(())
    } else {
        Err(format!("TLATeX's error writing {}", path.display()))
    }
}

/// Runs `latex <file>` in `directory` as `ExecuteCommand` does, discarding what it prints.
fn run_latex(directory: &Path, file: &str) -> Result<(), String> {
    std::process::Command::new("latex")
        .arg(file)
        .current_dir(directory)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .map(|_| ())
        .map_err(|error| format!("TLATeX's error running latex: {error}"))
}
