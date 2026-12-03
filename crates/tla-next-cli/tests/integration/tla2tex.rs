use crate::common;

use std::fs;
use std::path::{MAIN_SEPARATOR, Path};

#[test]
fn writes_named_outputs_and_copies_the_requested_extension() {
    let directory =
        std::env::temp_dir().join(format!("tla-next-tlatex-paths-{}", std::process::id()));
    let meta = directory.join("meta");
    fs::create_dir_all(&meta).unwrap();
    let golden = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tla-tex/tests/golden");
    let input = fs::read(golden.join("Counter.tla")).unwrap();
    fs::write(directory.join("Counter.tla"), &input).unwrap();
    fs::copy(golden.join("Counter.widths"), meta.join("align.log")).unwrap();
    let noop = if cfg!(windows) {
        "cmd /d /c rem"
    } else {
        "true"
    };
    let output = common::run(
        &directory,
        &[
            "tla2tex.TLA",
            "-alignOut",
            "align.measure",
            "-out",
            "book.tex",
            "-tlaOut",
            "copy",
            "-latexCommand",
            noop,
            "-ps",
            "-psCommand",
            noop,
            "-metadir",
            "meta",
            "-latexOutputExt",
            "tex",
            "Counter",
        ],
    );
    assert!(output.status.success(), "{}", common::stderr(&output));
    assert!(output.stderr.is_empty());
    let stdout = common::stdout(&output);
    let (messages, elapsed) = stdout.rsplit_once("Total execution time: ").unwrap();
    assert!(
        elapsed
            .trim_end()
            .strip_suffix(" seconds")
            .unwrap()
            .parse::<f32>()
            .unwrap()
            >= 0.0
    );
    assert_eq!(
        messages,
        format!(
            "tla2tex.TLA Version 1.0 created  12 Apr 2013\nWrote -tlaOut file copy.tla\nlooking for file: meta{MAIN_SEPARATOR}align\nlooking for file: meta{MAIN_SEPARATOR}align.log\nlooking for file: meta{MAIN_SEPARATOR}book\nTLATeX tex output written on book.tex, from meta.\nTLATeX Postscript (or pdf) output written on book.ps (or book.pdf).\nlooking for file: meta{MAIN_SEPARATOR}book.tex\n"
        )
    );
    assert_eq!(fs::read(directory.join("copy.tla")).unwrap(), input);
    assert_eq!(
        fs::read(meta.join("align.tex")).unwrap(),
        fs::read(golden.join("Counter.align.tex")).unwrap()
    );
    let expected = fs::read(golden.join("Counter.tex")).unwrap();
    assert_eq!(fs::read(meta.join("book.tex")).unwrap(), expected);
    assert_eq!(fs::read(directory.join("Counter.tex")).unwrap(), expected);
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn no_tex_reports_the_pinned_tools_unknown_option_error() {
    let output = common::run(&std::env::temp_dir(), &["tla2tex.TLA", "-noTeX", "Counter"]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        common::stdout(&output),
        "tla2tex.TLA Version 1.0 created  12 Apr 2013\nTLATeX command-line error: Unknown option: -noTeX.\nUse -help option for more information.\n"
    );
    assert_eq!(
        common::stderr(&output),
        "Exception in thread \"main\" tla2tex.TLA2TexException: TLATeX command-line error: Unknown option: -noTeX.Use -help option for more information.\n\tat tla2tex.TLA.CommandLineError(TLA.java:760)\n\tat tla2tex.TLA.GetArguments(TLA.java:618)\n\tat tla2tex.TLA.runTranslation(TLA.java:163)\n\tat tla2tex.TLA.main(TLA.java:150)\n"
    );
}

#[test]
fn decline_after_alignment_restores_both_outputs() {
    let directory =
        std::env::temp_dir().join(format!("tla-next-tlatex-decline-{}", std::process::id()));
    fs::create_dir_all(&directory).unwrap();
    fs::write(
        directory.join("M.tla"),
        "---- MODULE M ----\nx == 0\n====\n",
    )
    .unwrap();
    fs::write(directory.join("M.tex"), "previous tex").unwrap();
    fs::write(directory.join("M.log"), "\\%{invalid\n").unwrap();
    let noop = if cfg!(windows) {
        "cmd /d /c rem"
    } else {
        "true"
    };
    let output = common::run(
        &directory,
        &["tla2tex.TLA", "-latexCommand", noop, "-tlaOut", "copy", "M"],
    );
    assert!(output.stdout.is_empty());
    assert!(common::stderr(&output).starts_with("tla-next: not native yet: "));
    assert_eq!(fs::read(directory.join("M.tex")).unwrap(), b"previous tex");
    assert!(!directory.join("copy.tla").exists());
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn reports_where_tokenization_reached_end_of_input() {
    let directory =
        std::env::temp_dir().join(format!("tla-next-tlatex-eof-{}", std::process::id()));
    fs::create_dir_all(&directory).unwrap();
    for (spec, message, line) in [
        ("", "Input ended before beginning of module", 1624),
        (
            "---- MODULE M ----\n",
            "Input ended before end of module",
            985,
        ),
        (
            "---- MODULE M ----\n(* unfinished",
            "Input ended in the middle of a multi-line comment",
            1567,
        ),
    ] {
        fs::write(directory.join("M.tla"), spec).unwrap();
        let output = common::run(&directory, &["tla2tex.TLA", "M"]);
        assert_eq!(output.status.code(), Some(1));
        assert_eq!(
            common::stdout(&output),
            format!(
                "tla2tex.TLA Version 1.0 created  12 Apr 2013\n\nTLATeX unrecoverable error:\n\n -- {message}.\n\n"
            )
        );
        assert_eq!(
            common::stderr(&output),
            format!(
                "Exception in thread \"main\" tla2tex.TLA2TexException: TLATeX unrecoverable error: -- {message}.\n\tat tla2tex.Debug.ReportError(Debug.java:26)\n\tat tla2tex.TokenizeSpec.Tokenize(TokenizeSpec.java:{line})\n\tat tla2tex.TLA.runTranslation(TLA.java:177)\n\tat tla2tex.TLA.main(TLA.java:150)\n"
            )
        );
    }
    fs::remove_dir_all(directory).unwrap();
}
