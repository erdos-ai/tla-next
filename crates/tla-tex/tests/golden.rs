//! Files recorded with the pinned tla2tex.TLA, using `-alignOut measure` to keep
//! the alignment pass and the `\\%{line}{item}{dist}` measurements from measure.log.

use std::path::Path;
use tla_tex::Options;

fn read(name: &str, extension: &str) -> String {
    let filename = format!("{name}.{extension}");
    std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/golden")
            .join(&filename),
    )
    .unwrap_or_else(|error| panic!("{filename}: {error}"))
}

fn check(name: &str, output: &str, options: Options) -> tla_tex::Module {
    let mut module =
        tla_tex::parse(&read(name, "tla"), options).expect("a module TLATeX sets natively");
    assert_eq!(
        tla_tex::alignment_file(&module),
        read(name, "align.tex"),
        "{name}.align.tex"
    );
    tla_tex::set_dimensions(&mut module, &read(name, "widths")).expect("widths");
    assert_eq!(
        tla_tex::latex_file(&module),
        read(output, "tex"),
        "{output}.tex"
    );
    module
}

#[test]
fn comment_free_modules() {
    for name in ["Counter", "Junctions", "Proofs", "Strings"] {
        check(name, name, Options::default());
    }
}

fn style() -> Options {
    Options {
        user_style: Some("tlatex".into()),
        ..Options::default()
    }
}

#[test]
fn comments() {
    check("Comments", "Comments", style());
}

#[test]
fn no_prolog_or_epilog() {
    check(
        "Comments",
        "BodyOnly",
        Options {
            print_prolog: false,
            print_epilog: false,
            ..style()
        },
    );
}

#[test]
fn shaded_boxes() {
    check(
        "Boxes",
        "Boxes",
        Options {
            shading: true,
            gray_level: 0.75,
            pt_size: 11,
            line_numbers: true,
            text_width: 400,
            text_height: 620,
            h_offset: 5,
            v_offset: -3,
            ..style()
        },
    );
}

#[test]
fn embedded_fragments() {
    let module = check(
        "Fragments",
        "Fragments",
        Options {
            tla_comments: true,
            ..style()
        },
    );
    assert_eq!(tla_tex::tla_file(&module), read("Fragments", "ascii.tla"));
}

#[test]
fn paragraphs_and_multiline_tex() {
    let module = check("Paragraphs", "Paragraphs", style());
    assert_eq!(tla_tex::tla_file(&module), read("Paragraphs", "ascii.tla"));
}

#[test]
fn malformed_comments() {
    assert!(matches!(
        tla_tex::parse(
            "---- MODULE M ----\n(* unclosed\n====\n",
            Options::default()
        ),
        Err(tla_tex::ParseError::UnexpectedEof { .. })
    ));
    for text in [
        "---- MODULE M ----\nVARIABLE x\n(* first with x\n   `. text .'\n   end *)\n====\n",
        "---- MODULE M ----\n\\* `. \\end{verbatim} .'\n====\n",
    ] {
        assert!(matches!(
            tla_tex::parse(text, Options::default()),
            Err(tla_tex::ParseError::NotYet(_))
        ));
    }
}
