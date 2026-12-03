# Architecture

TLA Next is organized as a **zero-third-party-dependency Rust workspace** at the repository root (`Cargo.toml`, `crates/`, `tools/`) paired with a thin TypeScript/JavaScript package in [`js/`](../js) that ships prebuilt N-API addons, standalone CLI binaries, and a WebAssembly module.

Every crate in the workspace depends exclusively on the Rust standard library (`std`) and sibling workspace crates.

---

## Execution Pipeline

```mermaid
flowchart LR
  Source["TLA+ / PlusCal / .cfg"] --> Front["tla-front\n(Lexer, SANY, PlusCal, Lowering)"]
  Front --> IR["tla-ir\n(Arena IR)"]
  IR --> Engine["tla-engine\n(Parallel BFS / DFID / Sim)"]
  IR --> Live["tla-live\n(Tableau & SCC Liveness)"]
  IR --> Trace["tla-trace\n(Exact Replay & Coverage)"]
  Engine --> Values["tla-values\n(Store, FP64, Formatting)"]
  Live --> Values
  Trace --> Values
  Source --> Prover["prover/*\n(Obligations, Zenon, Isabelle, SMT, PTL)"]
  Source --> Tex["tla-tex\n(TLATeX)"]
  Engine --> Check["tla-next-check\n(CLI, REPL, DAP, Distributed)"]
  Prover --> Check
  Tex --> Check
  Check --> CLI["tla-next-cli\n(Native Binary)"]
  Check --> Host["tla-next-host\n(Virtual FS & Hooks)"]
  Host --> NAPI["tla-next-napi\n(Node/Bun Addon)"]
  Host --> WASM["tla-next-wasm\n(Browser / Fallback)"]
```

---

## Workspace Crates

### Front End & IR
| Crate | Path | Responsibility |
| --- | --- | --- |
| `tla-front` | [`crates/tla-front`](../crates/tla-front) | TLA+ lexer, SANY parser, semantic & level analyzer, `XMLExporter`, PlusCal translator (`pcal.trans`), Java override tables, and IR lowering |
| `tla-ir` | [`crates/tla-ir`](../crates/tla-ir) | Compact arena-allocated intermediate representation shared by the engine, liveness checker, and trace replayer |
| `tla-tex` | [`crates/tla-tex`](../crates/tla-tex) | TLATeX lexer, parser, and LaTeX generator |

### Model Checking, Values & Tracing
| Crate | Path | Responsibility |
| --- | --- | --- |
| `tla-values` | [`crates/tla-values`](../crates/tla-values) | Interned value store, TLC-compatible FP64 fingerprinting, TLC pretty-printing, and JSON serialization |
| `tla-engine` | [`crates/tla-engine`](../crates/tla-engine) | Bytecode/evaluator compilation, parallel state-space search (BFS, DFID, simulation), symmetry reduction, views, disk spilling, checkpoints, and distributed worker engine |
| `tla-live` | [`crates/tla-live`](../crates/tla-live) | Liveness tableau construction, behavior graph, fairness tracking, and SCC cycle detection |
| `tla-trace` | [`crates/tla-trace`](../crates/tla-trace) | Exact TLC trace reconstruction, lazy-value & side-effect replay, `-dumpTrace`/`-loadTrace`, `-generateSpecTE`, and action coverage |
| `tla-dap` | [`crates/tla-dap`](../crates/tla-dap) | Debug Adapter Protocol (DAP) debugger state machine ([design](design/debugger.md)) |

### Native Proof Checker (`crates/prover/`)
| Crate | Path | Responsibility |
| --- | --- | --- |
| `prove-obligations` | [`crates/prover/obligations`](../crates/prover/obligations) | TLAPS proof parsing, obligation generation, normalization, and fingerprinting |
| `tla-next-prover` | [`crates/prover/prover`](../crates/prover/prover) | Multi-backend driver, `.tlacache` OCaml-marshal persistence, SPASS/TPTP & backend dispatch |
| `prove-zenon` | [`crates/prover/zenon`](../crates/prover/zenon) | First-order tableau prover (Zenon port) |
| `prove-isabelle` | [`crates/prover/isabelle`](../crates/prover/isabelle) | Isabelle/TLA+ Pure kernel, simplifier, and Isar verifier |
| `prove-smt` | [`crates/prover/smt`](../crates/prover/smt) | Native SMT solver (EUF, LIA/LRA, NLSAT, quantifiers/MBQI, tactics) |
| `prove-ptl` | [`crates/prover/ptl`](../crates/prover/ptl) | Propositional temporal logic prover (LS4 port) |
| `prove-solver` | [`crates/prover/solver`](../crates/prover/solver) | Core CDCL SAT solver |
| `prove-num` | [`crates/prover/num`](../crates/prover/num) | Exact arbitrary-precision integers and rationals |
| `prove-decide` | [`crates/prover/decide`](../crates/prover/decide) | Shared step limits, deadlines, and cancellation tokens |

### Entry Points, Bindings & Tools
| Crate | Path | Responsibility |
| --- | --- | --- |
| `tla-next-check` | [`crates/tla-next-check`](../crates/tla-next-check) | Unified CLI argument parsing, TLC/SANY/`tlapm`/PlusCal/TLATeX/REPL/DAP/distributed dispatch, and exact TLC output formatting |
| `tla-next-cli` | [`crates/tla-next-cli`](../crates/tla-next-cli) | Standalone `tla-next` executable and 2,000+ end-to-end integration fixtures |
| `tla-next-host` | [`crates/tla-next-host`](../crates/tla-next-host) | In-process host boundary (virtual filesystem, callbacks, structured outcomes) shared by N-API and WASM |
| `tla-next-napi` | [`crates/tla-next-napi`](../crates/tla-next-napi) | Zero-dependency raw N-API `cdylib` (`tla-next-engine.node`) for Node.js and Bun |
| `tla-next-wasm` | [`crates/tla-next-wasm`](../crates/tla-next-wasm) | `wasm32-unknown-unknown` build (`tla-next-engine.wasm`) for browsers and hosts without `process.dlopen` |
| `distributed` | [`tools/distributed`](../tools/distributed) | Distributed search coordinator/worker integration harness |
| `replay` | [`tools/replay`](../tools/replay) | Expression & set-enumeration oracle replay tool |

---

## Internal Design Documents

- [Debugger (`tla-dap`)](design/debugger.md)
- [Distributed Model Checking](design/distributed.md)
- [PlusCal Translation Rules](design/pluscal-rules.md)
