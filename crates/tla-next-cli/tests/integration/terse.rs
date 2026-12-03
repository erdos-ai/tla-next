use crate::common;

#[test]
fn writes_lazy_constructors_and_eager_values_as_tlc_does() {
    let (output, directory) = common::run_named(
        "terse",
        "Terse",
        (include_str!("../terse/Terse.tla"), "INIT Init\nNEXT Next\n"),
        &[
            "-terse",
            "-noGenerateSpecTE",
            "-userFile",
            "printed.txt",
            "Terse",
        ],
    );
    assert_eq!(output.status.code(), Some(0), "{}", common::stderr(&output));
    assert_eq!(
        std::fs::read(directory.join("printed.txt")).unwrap(),
        include_bytes!("../terse/terse.txt"),
    );
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn prints_the_domain_of_each_filter_as_tlc_recovered_it() {
    let (output, directory) = common::run_named(
        "terse-filter-trace",
        "Filter",
        (
            include_str!("../terse/Filter.tla"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        &["-terse", "-noGenerateSpecTE", "Filter"],
    );
    assert_eq!(
        output.status.code(),
        Some(12),
        "{}",
        common::stderr(&output)
    );
    assert!(
        common::stdout(&output).contains(include_str!("../terse/filter-trace.txt")),
        "{}",
        common::stdout(&output)
    );
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn prints_eager_composite_operands_through_parameters_and_quantifiers() {
    let module = "\
---- MODULE EagerTerse ----
EXTENDS Naturals, TLC
VARIABLE x
P(v) == PrintT(v)
Q(v) == v[1] = 1 /\\ PrintT(v)
Init ==
    /\\ x = 0
    /\\ P(<<1, 2>>)
    /\\ Q(<<1, 2>>)
    /\\ \\E i \\in {1} : P(<<i, 3>>) /\\ PrintT(ToString(<<i, 4>>))
Next == x' = [i \\in {1} |-> i][1]
====
";
    let (output, directory) = common::run_named(
        "terse-eager-param",
        "EagerTerse",
        (module, "INIT Init\nNEXT Next\n"),
        &[
            "-terse",
            "-noGenerateSpecTE",
            "-userFile",
            "printed.txt",
            "EagerTerse",
        ],
    );
    assert_eq!(output.status.code(), Some(0), "{}", common::stderr(&output));
    assert_eq!(
        std::fs::read_to_string(directory.join("printed.txt")).unwrap(),
        "<<1, 2>>\n<<1, 2>>\n<<1, 3>>\n\"<<1, 4>>\"\n",
    );
    std::fs::remove_dir_all(directory).unwrap();
}
