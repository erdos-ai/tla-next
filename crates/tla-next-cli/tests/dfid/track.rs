#[test]
fn track_before_and_after_the_first_worker_starts() {
    for name in [
        "track-assumption",
        "track-constant",
        "track-init",
        "track-constraint",
        "track-invariant",
        "track-replay",
        "track-worker",
        "track-violation",
    ] {
        super::check_against_tlc(name, name, "1", None, "10");
    }
}

#[test]
fn reports_track_coverage_on_workers_and_during_initialization() {
    for name in [
        "track-init",
        "track-invariant",
        "track-constraint",
        "track-worker",
        "track-replay",
    ] {
        super::check_run(name, name, "1", None, "10", true);
    }
}
