# TLA Next

TLA Next (`tla-next`) is a dependency-free, fast replacement for the TLA+ toolkit in Rust and WebAssembly.

## Goals

- **Full TLA+ toolkit parity.** Drop-in parity with TLC, SANY, `tlapm` (TLAPS), PlusCal (`pcal.trans`), TLATeX, TLC's REPL, the DAP debugger, and distributed checking: same options, same output, byte for byte.
- **Runs everywhere.** Native binaries for Linux (x64/arm64, glibc/musl), macOS (arm64/x64), and Windows (x64), plus WebAssembly for browsers and any JS host.
- **Zero runtime dependencies.** No JVM, no external solver binaries, Rust `std` only (no third-party crates), and zero runtime npm dependencies.
- **Fast, after correctness.** Measure performance changes before and after with repeatable benchmarks (`.depot/workflows/benchmark.yml` or `compare.yml` in CI when available, or local `bun run --filter tla-next bench:suite`).

## The Oracle

People and agents trust a verifier's verdict without re-deriving it, so a wrong answer is worse than no answer.

- Upstream `tlaplus/tlaplus` (pinned at `TLC_COMMIT` in `.depot/workflows/benchmark.yml`) and `tlapm` define correct. Read their source and run the real tools — never work from memory of TLA+ semantics.
- Output either matches the reference byte for byte or declines cleanly with `tla-next: not native yet: <reason>` (restoring any files written before the decline).
- Never regress a working match into a decline unless it only matched by chance.
- Never weaken a test, recorded output, or known-differences list to get green. Fix the cause.
- Exception to byte identity: TLC's binary trace file (`.bin` from `-dumpTrace tlc` and trace exploration specs), whose string intern numbers depend on JVM method order — parity means TLC's `-loadTrace` reads it back to the same trace.

## Principles

- **Build for the long run.** Optimize for sound architecture, not minimal diffs.
- **Rust owns the product.** Keep new logic in Rust crates; `js/` is a thin JS/WASM wrapper.
- **No timeouts.** A check runs until it finishes or the user stops it.
- **Minimal comments and docs.** Comment only constraints the code cannot express; do not write session diaries or docs duplicating the code.

## Verification

Before handing work back:

- **JS / TS:** `bun run typecheck`, `bun run lint`, `bun run format:check`, `bun run test`
- **Rust:** `cargo fmt --check`, `cargo clippy --locked --all-targets -- -D warnings`, `cargo test --locked`
- **Parity:** Changes to the front end, engine, or traces also need a clean parity run (locally via `bun run --filter tla-next conformance` and `conformance:differential`, or `.depot/workflows/parity.yml` in CI).
- **Platforms:** Changes affecting OS behavior, CLI/packaging, or bindings should also pass `.github/workflows/platforms.yml` (macOS and Windows).

## Commits

Use conventional commits (`type(scope): summary`), one concern per commit and PR. Keep branch names short (at most three hyphenated words, no prefix).
