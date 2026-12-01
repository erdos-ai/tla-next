//! The values of Prove It's native engine: a hash-consed store of TLA+ values that hands out the
//! same ids as `src/engine/store.ts` for the same operations, TLC's order and the places where TLC
//! fails to compare, TLC's FP64 fingerprints of values and states, TLC's text of values, and
//! `src/transfer.ts`'s encoding of states.

pub mod fingerprint;
pub mod json;
pub mod print;
pub mod random;
pub mod store;
pub mod trace;
pub mod transfer;
pub mod written;

use std::sync::atomic::{AtomicUsize, Ordering};
pub use store::{Bail, Id, Store};

/// The prefix of the names of TLC's named registers (`TLCGetSet.NAMED_REGISTER_PREFIX`).
pub const NAMED_REGISTER_PREFIX: &str = "s:";

/// The prefix of a key of TLCGet and TLCSet that names a Java system property, whose value
/// `System.getProperty` gives with the key as the default.
pub const JAVA_PROPERTY_PREFIX: &str = "-D";

/// The path `java.io.File` holds of a name on Unix (`UnixFileSystem.normalize`): without repeated
/// slashes or a final one.
pub fn java_file_path(path: &str) -> String {
    let mut normalized = String::with_capacity(path.len());
    for character in path.chars() {
        if character == '/' && normalized.ends_with('/') {
            continue;
        }
        normalized.push(character);
    }
    if normalized.len() > 1 && normalized.ends_with('/') {
        normalized.pop();
    }
    normalized
}

/// Whether `TLCGetSet.TLCGetStringValue` knows no such key, where it fails ("TLCGet(foo) was
/// undefined."): not one of the keys of its run, a named register or a system property.
pub fn is_unknown_tlc_get_key(key: &str) -> bool {
    !matches!(
        key,
        "diameter"
            | "generated"
            | "distinct"
            | "queue"
            | "duration"
            | "stats"
            | "config"
            | "revision"
            | "spec"
            | "level"
            | "action"
            | "all"
            | "all:named"
    ) && !key.starts_with(NAMED_REGISTER_PREFIX)
        && !key.starts_with(JAVA_PROPERTY_PREFIX)
}

/// Where the JVM and its libraries name the system properties they set themselves.
pub const JVM_PROPERTY_NAMESPACES: [&str; 16] = [
    "java.", "javax.", "jdk.", "sun.", "os.", "user.", "file.", "line.", "path.", "native.",
    "stdout.", "stderr.", "awt.", "http.", "https.", "ftp.",
];

/// Where TLC and the libraries it bundles name the system properties they read.
pub const TLC_PROPERTY_NAMESPACES: [&str; 9] = [
    "tlc2", "tla2", "pcal", "util", "org.", "com.", "net.", "io.", "lambda",
];

/// Whether TLCSet may set the system property of this name as the native checker follows it: one
/// with a name, that neither the JVM nor TLC reads, whose value TLC's run then doesn't depend on.
pub fn is_settable_property(name: &str) -> bool {
    !name.is_empty()
        && !JVM_PROPERTY_NAMESPACES
            .iter()
            .chain(&TLC_PROPERTY_NAMESPACES)
            .any(|namespace| name.starts_with(namespace))
}

/// TLCGlobals.setBound for a ValueVec built from its default empty capacity.
pub const SET_BOUND: usize = 1_000_000;
pub const SET_BOUND_EXCEEDED: Bail = Bail("constructed a set with too many elements");

/// Why a run under a `-maxSetSize` past the default declines where TLC at the default bound would
/// throw: a larger bound only removes `ValueVec` and `StateVec` failures, so a run that never
/// reaches the default bound is TLC's at any larger one, and one that reaches it isn't modeled.
pub const PAST_DEFAULT_SET_BOUND: Bail =
    Bail("unsupported: a set past TLC's default bound under a larger -maxSetSize");

/// A check under a `-maxSetSize` past [`SET_BOUND`], for as long as it is held. The bound is the
/// check's own: its journal holds it, which every thread of the check takes ([`written`]).
pub struct RaisedSetBound(written::Journal);

/// How many checks hold a raised bound, which a thread outside any check's journal, where it
/// can't tell whose bound it runs under, takes for its own: declining there is never wrong.
static RAISED_SET_BOUND_CHECKS: AtomicUsize = AtomicUsize::new(0);

impl Drop for RaisedSetBound {
    fn drop(&mut self) {
        self.0.set_set_bound_raised(false);
        RAISED_SET_BOUND_CHECKS.fetch_sub(1, Ordering::Relaxed);
    }
}

/// Takes a `-maxSetSize` past [`SET_BOUND`] for the check this thread runs, until the returned
/// guard drops; none outside a check, which has no journal to hold it.
pub fn raise_set_bound() -> Option<RaisedSetBound> {
    let journal = written::current()?;
    journal.set_set_bound_raised(true);
    RAISED_SET_BOUND_CHECKS.fetch_add(1, Ordering::Relaxed);
    Some(RaisedSetBound(journal))
}

/// How many times the check this thread runs reached [`SET_BOUND`] under a raised bound, so it can
/// tell a run that reached it from the count before and after, even where a caller caught the
/// failure as TLC catches the throw at the default bound.
pub fn count_default_set_bound_reached() -> usize {
    written::current().map_or(0, |journal| journal.count_set_bound_reached())
}

/// Whether reaching [`SET_BOUND`] declines, after noting it, rather than failing as TLC does at the
/// default bound.
pub fn is_past_default_declined() -> bool {
    match written::current() {
        Some(journal) if journal.is_set_bound_raised() => {
            journal.note_set_bound_reached();
            true
        }
        Some(_) => false,
        None => RAISED_SET_BOUND_CHECKS.load(Ordering::Relaxed) > 0,
    }
}

/// What reaching [`SET_BOUND`] stops with: TLC's failure, or the decline under a raised bound.
pub fn set_bound_reached() -> Bail {
    if is_past_default_declined() {
        PAST_DEFAULT_SET_BOUND
    } else {
        SET_BOUND_EXCEEDED
    }
}

/// Checks an emitted element before insertion, after computing it and before deduplication.
pub fn check_set_insertion(length: usize) -> Result<(), Bail> {
    if length >= SET_BOUND {
        Err(set_bound_reached())
    } else {
        Ok(())
    }
}

/// The stack the store's callers run it on. `compare`, `equals` and the transfer encoding follow
/// nested values by recursion, and a Rust stack overflow aborts the process rather than failing,
/// so they run on a thread whose stack holds values nested 100,000 deep, past where the TypeScript
/// store runs out of stack (between 10,000 and 30,000 in Bun). The stack is reserved, not
/// committed.
pub const NESTING_STACK_BYTES: usize = if cfg!(debug_assertions) {
    1024 * 1024 * 1024
} else {
    256 * 1024 * 1024
};

/// Runs work on a thread with a stack for deeply nested values, and returns what it returns.
pub fn on_nesting_stack<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    // WebAssembly runs on one thread, whose stack the module sets as it links.
    #[cfg(target_arch = "wasm32")]
    return work();
    #[cfg(not(target_arch = "wasm32"))]
    let journal = written::current();
    #[cfg(not(target_arch = "wasm32"))]
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(NESTING_STACK_BYTES)
            .spawn_scoped(scope, move || written::enter(journal.as_ref(), work))
            .expect("a thread for nested values")
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

#[cfg(test)]
mod tests {
    #[test]
    fn raises_the_set_bound_for_the_check_that_holds_it() {
        assert!(super::raise_set_bound().is_none());
        let mark = super::written::mark();
        let raised = super::raise_set_bound().expect("a check's journal");
        assert_eq!(
            super::check_set_insertion(super::SET_BOUND),
            Err(super::PAST_DEFAULT_SET_BOUND)
        );
        assert_eq!(super::count_default_set_bound_reached(), 1);
        // Another check, on a thread of its own, keeps the default bound.
        std::thread::spawn(|| {
            let _mark = super::written::mark();
            assert_eq!(
                super::check_set_insertion(super::SET_BOUND),
                Err(super::SET_BOUND_EXCEEDED)
            );
            assert_eq!(super::count_default_set_bound_reached(), 0);
        })
        .join()
        .unwrap();
        drop(raised);
        assert_eq!(
            super::check_set_insertion(super::SET_BOUND),
            Err(super::SET_BOUND_EXCEEDED)
        );
        super::written::release(mark);
    }

    #[test]
    fn java_file_path_drops_repeated_and_final_slashes() {
        for (path, normalized) in [
            ("/", "/"),
            ("//", "/"),
            ("a//b/", "a/b"),
            ("dir//vars.chkpt", "dir/vars.chkpt"),
            ("", ""),
        ] {
            assert_eq!(super::java_file_path(path), normalized);
        }
    }
}
