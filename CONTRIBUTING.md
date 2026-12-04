# Contributing to `tla-next`

Thank you for contributing to **`tla-next`**! Before opening a pull request, read [AGENTS.md](AGENTS.md) for the project's oracle rules, architecture principles, and commit hygiene.

---

## Prerequisites

- **Rust:** Toolchain pinned in [rust-toolchain.toml](rust-toolchain.toml) (`rustup toolchain install`, plus `rustup target add wasm32-unknown-unknown` for WebAssembly builds)
- **Bun:** `1.4.4` ([bun.com](https://bun.com))
- **Node.js:** `22+` (used by packaging and N-API integration tests)

---

## Local Development & Verification

The Rust workspace lives at the repository root and the JS/TS package lives in [`js/`](js).

```shell
# Install JS dev dependencies
bun install

# Rust checks (from repo root)
cargo fmt --check
cargo clippy --locked --all-targets -- -D warnings
CARGO_PROFILE_DEV_OPT_LEVEL=1 cargo test --locked

# WebAssembly lint check
cargo clippy --locked --target wasm32-unknown-unknown -p tla-next-wasm -- -D warnings

# JS / TS / N-API checks (from repo root)
bun run typecheck
bun run lint
bun run format:check
bun run test
```

Running a single Rust fixture suite:

```shell
CARGO_PROFILE_DEV_OPT_LEVEL=1 cargo test --locked -p tla-next-cli --test startup_checks
CARGO_PROFILE_DEV_OPT_LEVEL=1 cargo test --locked -p tla-next-cli --test front_constants
CARGO_PROFILE_DEV_OPT_LEVEL=1 cargo test --locked -p tla-next-cli --test tlcext_builtins
CARGO_PROFILE_DEV_OPT_LEVEL=1 cargo test --locked -p tla-next-cli --test sany
```

---

## Core Engineering Rules

1. **Zero external runtime dependencies.** Rust crates use `std` only (no third-party crates in `Cargo.toml`), and the npm package has zero runtime dependencies.
2. **Upstream TLC & `tlapm` are the oracle.** Never guess TLA+ semantics from memory. Read upstream source and verify against the pinned TLC commit (`TLC_COMMIT` in [`.depot/workflows/benchmark.yml`](.depot/workflows/benchmark.yml)) or pinned `tlapm` commit.
3. **Byte-for-byte parity or clean decline.** Output must match the reference tool byte for byte or exit cleanly with `tla-next: not native yet: <reason>`. Never weaken a test, recorded output, or `known-differences.json`.
4. **Rust owns the product.** Keep new model-checking, parsing, tracing, and proving logic in Rust crates; `js/src/` is a thin wrapper over N-API and WebAssembly.
5. **Measure performance reproducibly.** Run `js/scripts/bench-suite.ts` (or [`.depot/workflows/compare.yml`](.depot/workflows/compare.yml) / [`benchmark.yml`](.depot/workflows/benchmark.yml) when Depot CI is available) for performance claims.

---

## Pull Request Checklist

- Conventional commits (`type(scope): summary`), one concern per commit and PR.
- Short hyphenated branch names (at most three words, no prefix).
- All local Rust and Bun verification commands pass.
- Verification CI checks pass on the PR.
- Front-end, engine, or trace changes also pass a parity run (`.depot/workflows/parity.yml` or local `bun run conformance`).
- OS, CLI, packaging, or binding changes also pass GitHub Actions `Platforms` (`.github/workflows/platforms.yml`).
