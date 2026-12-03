# TLA Next

**TLA Next** (`tla-next`) is a zero-dependency, JVM-free replacement for the entire TLA+ toolkit, written in Rust and compiled to native binaries and WebAssembly.

It is a drop-in replacement for **TLC**, **SANY**, **`tlapm` (TLAPS)**, **PlusCal (`pcal.trans`)**, **TLATeX**, **TLC's REPL**, the **DAP debugger**, and **distributed checking**: it takes their options and prints what they print, byte for byte — while running **14× faster** than Java TLC at the geometric mean on a single core and **~15–16× faster** across multiple cores.

> Built by [Erdos](https://github.com/erdos-ai) to make formal verification fast, portable, and frictionless for engineers and coding agents alike.

---

## Highlights

- **Byte-for-byte TLC & toolkit parity.** Verified against pinned upstream `tlaplus/tlaplus` (`d8fb231`) and `tlapm`: **777/777** conformance models match TLC, **1,466/1,470** differential runs (default, `-tool`, `-generateSpecTE`, and 4-worker parallel) match byte for byte (4 known JVM-runtime differences, 0 unlisted diffs), and **2,000+ CLI/SANY/front-end/TLCExt fixtures** run natively with zero deterministic non-JVM declines. Where a spec depends on JVM-only internals, `tla-next` cleanly declines (`tla-next: not native yet: <reason>`) rather than printing a different answer.
- **Zero runtime dependencies.** No JVM, no external Z3/Zenon/Isabelle/LS4 installations required, Rust `std` only (zero third-party Cargo crates), and zero runtime npm dependencies.
- **Runs everywhere.** Prebuilt native N-API addons and standalone binaries for Linux (`x64`/`arm64`, glibc & musl), macOS (`arm64`/`x64`), and Windows (`x64`), plus a bundled WebAssembly build for browsers and other hosts.
- **Full native proof checker.** Built-in Rust ports of Zenon, Isabelle/TLA+, an SMT/CDCL/NLSAT solver, and LS4 propositional temporal logic — compatible with `tlapm` flags and `.tlacache` fingerprint files.

---

## Quick Start

### CLI

```shell
# Run directly with bunx / npx, or install globally
bun add -g tla-next

# Model checking (TLC options)
tla-next Spec.tla
tla-next -workers auto -deadlock Spec.tla

# Proof checking (tlapm options, zero external solvers required)
tla-next tlapm Module.tla

# SANY, PlusCal, TLATeX, REPL, and distributed modes
tla-next tla2sany.SANY Module.tla
tla-next pcal.trans Algorithm.tla
tla-next tla2tex.TLA Module.tla
```

### TypeScript / JavaScript / Browser WASM

```ts
import { check, prove } from "tla-next";

const result = await check({
  source: `---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Small == x < 3
====`,
  config: "INIT Init\nNEXT Next\nINVARIANT Small",
});

result.status; // "invariant-violation"
result.violations[0].headline; // "Invariant Small is violated."
result.violations[0].states.map((s) => s.variables.x.text); // ["0", "1", "2", "3"]
```

Both `check` and `prove` run in Node, Bun, and the browser. See [docs/library.md](docs/library.md) for the full API reference.

---

## Performance

Wall-clock time for a full run (process startup included), median of 5 interleaved runs on a 4-core AMD EPYC 9R45 (`depot-ubuntu-24.04-4`). Every timed cell matches TLC's verdict, distinct states, depth, and generated states.

| Model | Distinct states | TLC (1w) | TLC (4w) | tla-ts | tla-rs | `tla-next` (1w) | `tla-next` (4w) | Speedup vs TLC (4w) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `btree/MCbtree` | 374,727 | 21.32 s | 7.13 s | 9.03 s | fails | 0.75 s | **0.28 s** | **25.5×** |
| `Commit` | 282,251 | 4.26 s | 2.06 s | 3.74 s | 14.59 s | 0.30 s | **0.12 s** | **17.2×** |
| `TeachingConcurrency/SimpleRegular` | 277,726 | 3.17 s | 1.96 s | 3.09 s | 18.74 s | 0.47 s | **0.18 s** | **10.9×** |
| `Bakery-Boulangerie/MCBakery` | 655,200 | 5.93 s | 4.23 s | 8.14 s | fails | 0.70 s | **0.45 s** | **9.4×** |
| `summerset paxos/Paxos_MC` | 17,153 | 6.27 s | 2.59 s | 8.02 s | fails | 0.59 s | **0.29 s** | **8.9×** |
| `ccf consistency/MCSingleNode` | 63,449 | 3.40 s | 1.75 s | 2.45 s | 13.08 s | 0.41 s | **0.21 s** | **8.3×** |
| `Disruptor/MCDisruptor_MPMC` | 112,929 | 2.39 s | 1.19 s | 2.30 s | fails | 0.18 s | **0.16 s** | **7.4×** |
| `lamport_mutex/MCLamportMutex` | 724,274 | 9.13 s | 4.62 s | 11.94 s | 125.49 s | 1.59 s | **0.73 s** | **6.3×** |
| `ReadersWriters/MC` (liveness) | 21,527 | 1.73 s | 1.40 s | 1.99 s | fails | 0.06 s | **0.06 s** | **23.3×** |
| `ewd426/TokenRing` (liveness) | 46,656 | 1.33 s | 1.05 s | 1.43 s | 0.92 s | 0.09 s | **0.05 s** | **21.0×** |

Across all 18 models of the benchmark suite on 4 cores, `tla-next` on one worker is **13.98× faster** than TLC on one worker (**26.49× less CPU**), **11.30× faster** than `tla-ts`, and **30.97× faster** than `tla-rs` (on the 10/18 models `tla-rs` completes). On 4 workers, `tla-next` is **~16.0× faster** than 4-worker TLC at the geometric mean.

On 16 cores (`depot-ubuntu-24.04-16`), `tla-next` reaches **0.15 s** on `MCbtree` (vs 3.23 s for 16-worker TLC, **21.5× faster**, 141 MB vs 1,611 MB RSS) and **3.33 s** on 9.6M-state `mongodb/MCExactInitialSync` (vs 17.71 s for 16-worker TLC, 907 MB vs 1,748 MB RSS).

See [docs/benchmarks.md](docs/benchmarks.md) for the complete 4-core, 16-core, and large-model tables, pinned tool versions, and reproduction commands.

---

## Toolkit Coverage

| Tool | Invocation | Description |
| --- | --- | --- |
| **TLC Model Checker** | `tla-next [options] Spec.tla` | Parallel explicit-state BFS/DFID/simulation, liveness & fairness, symmetry, views, state dumps, checkpoints, trace exploration |
| **SANY** | `tla-next tla2sany.SANY Module.tla` | Full TLA+ parser, semantic analyzer, level checker, and `tla2sany.xml.XMLExporter` |
| **TLAPM Prover** | `tla-next tlapm [options] Module.tla` | Obligation generation, `.tlacache` fingerprints, built-in Zenon, Isabelle/TLA+, SMT, and LS4 backends |
| **PlusCal** | `tla-next pcal.trans [options] Module.tla` | PlusCal-to-TLA+ translator (`-wf`, `-sf`, `-termination`, `-label`, `-nocfg`, etc.) |
| **TLATeX** | `tla-next tla2tex.TLA Module.tla` | TLA+ pretty-printer and LaTeX typesetting |
| **TLC REPL** | `tla-next tlc2.REPL [expr]` | Expression evaluator and interactive REPL |
| **DAP Debugger** | `tla-next -debugger [options] Spec.tla` | Debug Adapter Protocol server for stepping TLA+ specs ([design](docs/design/debugger.md)) |
| **Distributed TLC** | `tla-next tlc2.tool.distributed.TLCServer ...` | Multi-node coordinator, worker, and distributed fingerprint set ([design](docs/design/distributed.md)) |

---

## Repository Structure

```
.
├── Cargo.toml            # Root Rust workspace (24 zero-dependency crates + 2 tools)
├── crates/
│   ├── tla-next-cli/     # Standalone `tla-next` binary & 2,000+ integration fixtures
│   ├── tla-next-check/   # CLI runner & dispatch for TLC, SANY, tlapm, PlusCal, TLATeX, REPL, DAP
│   ├── tla-next-host/    # Host/filesystem abstraction shared by CLI, N-API, and WASM
│   ├── tla-next-napi/    # Native Node/Bun N-API addon (`tla-next-engine.node`)
│   ├── tla-next-wasm/    # WebAssembly build (`tla-next-engine.wasm`)
│   ├── tla-front/        # Lexer, SANY parser, semantic & level checker, PlusCal, lowering
│   ├── tla-ir/           # Compact arena IR
│   ├── tla-values/       # Value store, fingerprinting, TLC formatting, JSON
│   ├── tla-engine/       # Parallel state-space explorer, symmetry, checkpoints
│   ├── tla-live/         # Tableau & SCC liveness checker
│   ├── tla-trace/        # Exact trace replay, evaluation, coverage, dumps
│   ├── tla-dap/          # Debug Adapter Protocol server
│   ├── tla-tex/          # TLATeX translator
│   └── prover/           # Native `tlapm` prover: obligations, Zenon, Isabelle, SMT, PTL, SAT, num
├── tools/                # Distributed harness & trace replay CLI
├── js/                   # Unscoped `tla-next` npm package, TS wrapper, scripts & unit tests
├── benchmarks/           # Local benchmark specs
├── tests/                # Shared conformance corpora, golden IRs, TLC recordings & fixtures
├── docs/                 # User guides, benchmarks, architecture & internal design docs
└── scripts/ci/           # Checksum-pinned toolchain bootstrap & packaging scripts
```

---

## Documentation

- **[CLI Reference](docs/cli.md)** — TLC, SANY, `tlapm`, PlusCal, TLATeX, REPL, DAP, and distributed options
- **[Library & WASM API](docs/library.md)** — `check`, `prove`, `parseModule`, `parseConfig`, `PlainValue` encoding, and error types
- **[Native Proof Checker](docs/prover.md)** — How `tla-next tlapm` proves obligations with zero external solver binaries
- **[Architecture](docs/architecture.md)** — Crate map, execution pipeline, and internal design docs
- **[Benchmarks](docs/benchmarks.md)** — Complete 4-core, 16-core, and large-model benchmark results and methodology
- **[Contributing](CONTRIBUTING.md)** — Building from source, running verification suites, and oracle rules
- **[CI Workflows](.depot/README.md)** — Depot CI verification, parity, benchmarking, and cross-platform builds

---

## Building from Source

Install [Bun](https://bun.com) `1.4.4`, Node `22+`, and the Rust toolchain pinned in [rust-toolchain.toml](rust-toolchain.toml):

```shell
# Build and test the Rust workspace
cargo build --release --locked -p tla-next-cli
cargo test --locked

# Build and test the JS/TS package + N-API bindings
bun install
bun run test
bun run typecheck
bun run lint
bun run format:check
```

---

## Credits

TLA Next began as a fork of [tla-ts](https://github.com/aidenybai/tla-ts) by Aiden Bai. Its semantics follow upstream TLC, SANY, and `tlapm`, and its built-in theorem provers are native Rust ports of Zenon, Isabelle/TLA+, Z3, and LS4; see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

## License

MIT — see [LICENSE](LICENSE) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
