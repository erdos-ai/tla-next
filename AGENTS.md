# Prove It

Prove It is a dependency-free, blazingly fast replacement for the entire TLA+ toolkit. The goal is to make formal verification fast, portable, and frictionless enough for agents and engineers iterating rapidly.

## North Star

- **Full TLA+ toolkit parity.** Drop-in parity with the whole TLA+ ecosystem — TLC, SANY, `tlapm` (TLAPS), PlusCal (`pcal.trans`), TLATeX, TLC's REPL, the DAP debugger, and distributed checking: same options, same output, byte for byte.
- **Runs everywhere.** First-class native binaries for Linux (x64/arm64, glibc/musl), macOS (arm64/x64), and Windows (x64), plus WebAssembly so everything runs in the browser and on any host.
- **Zero runtime dependencies.** No JVM, no external solver binaries required, Rust `std` only (no third-party crates), and zero runtime npm dependencies.
- **Blazingly fast, after correctness.** Speed is a core product goal once semantics match. Always measure before and after on Depot CI (`.depot/workflows/benchmark.yml` or `compare.yml`), never on a development machine.

## The Oracle

People and agents trust a verifier's verdict without re-deriving it, so a wrong answer is worse than no answer.

- Upstream `tlaplus/tlaplus` (pinned at `TLC_COMMIT` in `.depot/workflows/benchmark.yml`) and `tlapm` define correct. Read their source and run the real tools on specs — never work from memory of TLA+ semantics.
- Output either matches the reference byte for byte or declines cleanly with `prove-it: not native yet: <reason>` (restoring any files written before the decline).
- Never regress a working match into a decline unless it only matched by chance.
- Never weaken a test, recorded output, or known-differences list to get green. Fix the cause.
- The one exception to byte identity is TLC's binary trace file (`.bin` from `-dumpTrace tlc` and trace exploration specs): its string intern numbers depend on JVM method order, so parity means TLC's `-loadTrace` reads it back to the same trace.

## Principles

- **Build for the long run.** Judge a change by whether it improves the architecture, not by how small its diff is.
- **Rust owns the product.** Do not add new logic to TypeScript beyond the thin JS/WASM wrapper.
- **No timeouts.** A check runs until it finishes or the user stops it.
- **Minimal comments.** Only comment on a constraint the code cannot express.
- **Minimal docs.** Do not write session diaries, handoff notes, or docs that duplicate what the codebase already shows. Git history holds the record.

## Verification

Before handing work back:

- Run the JS/TS checks (`bun run typecheck`, `bun run lint`, `bun run format:check`, `bun run test`) and Rust checks (`cargo fmt --check`, `cargo clippy --locked --all-targets -- -D warnings`, `cargo test --locked` in `packages/prove-it/native`).
- Changes to the front end, engine, or traces also need a clean Depot Parity run (`.depot/workflows/parity.yml`).
- Changes affecting OS behavior, CLI/packaging, or bindings should also be verified with `.github/workflows/platforms.yml` (macOS and Windows).

## Commits

Conventional commits (`type(scope): summary`), one concern per commit and PR. Branch names are at most three hyphenated words with no prefix. Commits, PRs, and code name no model and carry no co-author trailer.
