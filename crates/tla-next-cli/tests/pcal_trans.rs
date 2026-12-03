use std::path::Path;
use std::process::Command;

#[test]
fn translates_each_fixture_as_pcal_trans_does() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/pluscal");
    let mut names: Vec<_> = std::fs::read_dir(&fixtures)
        .expect("the fixtures")
        .flatten()
        .filter(|entry| entry.path().is_dir())
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    assert!(!names.is_empty());
    for name in &names {
        let fixture = fixtures.join(name);
        let directory =
            std::env::temp_dir().join(format!("tla-next-pcal-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).expect("a directory");
        let input =
            std::fs::read(fixture.join("input").join(format!("{name}.tla"))).expect("the input");
        std::fs::write(directory.join(format!("{name}.tla")), &input).expect("the module");
        let args: Vec<String> = std::fs::read_to_string(fixture.join("args"))
            .map(|text| text.lines().map(str::to_owned).collect())
            .unwrap_or_default();
        let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
            .arg("pcal.trans")
            .args(&args)
            .arg(name)
            .current_dir(&directory)
            .output()
            .expect("the binary runs");
        let stderr = String::from_utf8_lossy(&output.stderr);
        let expected = fixture.join("expected");
        let log = std::fs::read_to_string(expected.join("stdout")).unwrap();
        assert_eq!(String::from_utf8_lossy(&output.stdout), log, "{name}");
        let status = std::fs::read_to_string(expected.join("status")).unwrap();
        assert_eq!(output.status.code(), status.trim().parse().ok(), "{name}");
        assert_eq!(
            stderr,
            std::fs::read_to_string(expected.join("stderr")).unwrap_or_default(),
            "{name}"
        );
        let module = format!("{name}.tla");
        for file in [module.clone(), format!("{name}.cfg"), "AST.tla".to_owned()] {
            let written = std::fs::read(directory.join(&file)).ok();
            // The recorder omits a module whose translation was byte-identical to its input on Unix.
            let recorded = std::fs::read(expected.join(&file))
                .ok()
                .or_else(|| (file == module).then(|| input.clone()));
            let rewrote = log.lines().any(|line| {
                line == format!("New file {file} written.") || line == format!("Wrote file {file}.")
            });
            let expected = recorded.map(|bytes| {
                let text = String::from_utf8(bytes).unwrap();
                if !cfg!(windows) || !rewrote {
                    text.into_bytes()
                } else if file == "AST.tla" {
                    windows_ast(&text).into_bytes()
                } else {
                    text.replace('\n', "\r\n").into_bytes()
                }
            });
            assert_eq!(written, expected, "{name}: {file}");
        }
        std::fs::remove_dir_all(&directory).ok();
    }
}

// On Windows, pcal.trans uses CRLF between AST.tla fields and preserves LF within the AST.
fn windows_ast(text: &str) -> String {
    let lines: Vec<&str> = text.split_terminator('\n').collect();
    let (head, rest) = lines.split_at(5);
    let (ast, tail) = rest.split_at(rest.len() - 1);
    let mut elements: Vec<String> = head.iter().map(|line| (*line).to_owned()).collect();
    elements.push(ast.join("\n"));
    elements.push(tail[0].to_owned());
    elements.iter().map(|line| format!("{line}\r\n")).collect()
}

#[test]
fn retranslates_with_a_user_config_and_preserves_the_requested_backup() {
    let directory = std::env::temp_dir().join(format!("tla-next-pcal-cfg-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    let name = "ProcedureUniprocess";
    let module = directory.join(format!("{name}.tla"));
    let backup = directory.join(format!("{name}.old"));
    let cfg = directory.join(format!("{name}.cfg"));
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/pluscal")
        .join(name);
    let source = std::fs::read_to_string(fixture.join("input/ProcedureUniprocess.tla")).unwrap();
    let recorded =
        std::fs::read_to_string(fixture.join("expected/ProcedureUniprocess.tla")).unwrap();
    let original = source.replace('\n', "\r\n");
    let delimiter = "\\* Add statements after this line.";
    let user_config = format!("{delimiter}\nSPECIFICATION Custom\nINVARIANT Safe\n");
    std::fs::write(&module, &original).unwrap();
    std::fs::write(&cfg, format!("SPECIFICATION Obsolete\n{user_config}")).unwrap();
    let run = |options: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_tla-next"))
            .arg("pcal.trans")
            .args(options)
            .arg(name)
            .current_dir(&directory)
            .output()
            .unwrap()
    };
    let end = if cfg!(windows) { "\r\n" } else { "\n" };
    for options in [
        &["-termination", "-nof", "-unixEOL"][..],
        &["-termination", "-nof", "-noold"][..],
    ] {
        let output = run(options);
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty());
        assert!(String::from_utf8_lossy(&output.stdout).contains(
            "File ProcedureUniprocess.cfg already contains SPECIFICATION statement,\n   so new one not written."
        ));
        assert_eq!(
            std::fs::read_to_string(&module).unwrap(),
            recorded.replace('\n', end)
        );
        assert_eq!(std::fs::read_to_string(&backup).unwrap(), original);
        assert_eq!(
            std::fs::read_to_string(&cfg).unwrap(),
            format!(
                "PROPERTY Termination\nCONSTANT defaultInitValue = defaultInitValue\n{user_config}"
            )
            .replace('\n', end)
        );
    }

    std::fs::write(&module, original).unwrap();
    std::fs::write(&cfg, [0xff]).unwrap();
    let output = run(&[]);
    assert_eq!(output.status.code(), Some(255));
    assert!(String::from_utf8_lossy(&output.stdout).ends_with(
        "New file ProcedureUniprocess.tla written.\n\nUnrecoverable error:\n -- Error reading file ProcedureUniprocess.cfg..\n\n"
    ));
    assert_eq!(
        std::fs::read_to_string(&module).unwrap(),
        recorded.replace('\n', end)
    );
    assert_eq!(std::fs::read(&cfg).unwrap(), [0xff]);
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn ends_ast_lines_as_windows_does() {
    let text = "a\nb\nc\n \nast == \n[x |-> 1,\n y |-> 2]\n===\n";
    assert_eq!(
        windows_ast(text),
        "a\r\nb\r\nc\r\n \r\nast == \r\n[x |-> 1,\n y |-> 2]\r\n===\r\n"
    );
}

#[test]
fn declines_the_spec_options_that_run_tlc_and_writes_nothing() {
    let name = "VersionOmitPc";
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/pluscal")
        .join(name);
    let input = std::fs::read(fixture.join(format!("input/{name}.tla"))).unwrap();
    for (options, reason) in [
        (&["-myspec", "Mine"][..], "-myspec"),
        (&["-myspec2", "Mine"][..], "-myspec2"),
        (
            &["-spec", "/tla2sany/StandardModules/Naturals"][..],
            "-spec",
        ),
        (&["-spec2", "../PlusCal2"][..], "-spec2"),
    ] {
        let directory = std::env::temp_dir().join(format!(
            "tla-next-pcal-spec-{reason}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join(format!("{name}.tla")), &input).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
            .arg("pcal.trans")
            .args(options)
            .arg(name)
            .current_dir(&directory)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{options:?}");
        assert!(output.stdout.is_empty(), "{options:?}");
        assert_eq!(
            String::from_utf8_lossy(&output.stderr),
            format!(
                "tla-next: not native yet: pcal.trans's {reason}, which translates by running TLC\n"
            )
        );
        let mut files: Vec<_> = std::fs::read_dir(&directory)
            .unwrap()
            .flatten()
            .map(|entry| entry.file_name().to_string_lossy().into_owned())
            .collect();
        files.sort();
        assert_eq!(files, [format!("{name}.tla")], "{options:?}");
        assert_eq!(
            std::fs::read(directory.join(format!("{name}.tla"))).unwrap(),
            input
        );
        std::fs::remove_dir_all(&directory).unwrap();
    }
}
