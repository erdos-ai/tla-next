//! Each module under `golden/` against what TLATeX of the TLA+ tools writes for it: the
//! alignment file (`.align.tex`), and the typeset module (`.tex`) from the widths LaTeX measured
//! in that alignment file (`.widths`, the `\%{line}{item}{dist}` lines of its log).

use std::path::Path;

fn check(name: &str) {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/golden");
    let read = |extension: &str| {
        std::fs::read_to_string(directory.join(format!("{name}.{extension}")))
            .unwrap_or_else(|error| panic!("{name}.{extension}: {error}"))
    };
    let mut module = tla_tex::parse(&read("tla"), tla_tex::Options::default())
        .expect("a module TLATeX sets natively");
    assert_eq!(
        tla_tex::alignment_file(&module),
        read("align.tex"),
        "{name}.align.tex"
    );
    tla_tex::set_dimensions(&mut module, &read("widths")).expect("widths");
    assert_eq!(tla_tex::latex_file(&module), read("tex"), "{name}.tex");
}

#[test]
fn counter() {
    check("Counter");
}

#[test]
fn junctions() {
    check("Junctions");
}

#[test]
fn proofs() {
    check("Proofs");
}

#[test]
fn strings() {
    check("Strings");
}

#[test]
fn a_comment_declines() {
    let declined = tla_tex::parse(
        "---- MODULE M ----\nx == 1 \\* one\n====\n",
        tla_tex::Options::default(),
    );
    assert!(declined.is_err());
    let declined = tla_tex::parse(
        "---- MODULE M ----\n(* one *)\nx == 1\n====\n",
        tla_tex::Options::default(),
    );
    assert!(declined.is_err());
}

#[test]
fn text_around_the_module_declines() {
    assert!(
        tla_tex::parse(
            "Some prose\n---- MODULE M ----\nx == 1\n====\n",
            tla_tex::Options::default()
        )
        .is_err()
    );
    assert!(
        tla_tex::parse(
            "---- MODULE M ----\nx == 1\n====\nmore prose\n",
            tla_tex::Options::default()
        )
        .is_err()
    );
}
