# TLA Next

A zero-dependency, JVM-free TLA+ toolkit in Rust and WebAssembly by [Erdos](https://github.com/erdos-ai). Drop-in replacement for TLC, SANY, `tlapm`, PlusCal (`pcal.trans`), TLATeX, TLC's REPL, the DAP debugger, and distributed checking — same options, same output byte for byte, **14–16× faster** than Java TLC.

## Install & Usage

```shell
bun add -g tla-next

tla-next Spec.tla                 # TLC model checking (-workers auto, -deadlock, ...)
tla-next tlapm Module.tla         # Native proof checking (Zenon, Isabelle, SMT, LS4 built in)
tla-next tla2sany.SANY Mod.tla    # SANY parser & level checker
tla-next pcal.trans Algo.tla      # PlusCal translator
```

As a library (Node, Bun, and browser WebAssembly — zero runtime dependencies):

```ts
import { check } from "tla-next";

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
result.violations[0].states.map((s) => s.variables.x.text); // ["0", "1", "2", "3"]
```

## Speed

Wall-clock median of 5 runs (startup included) on a 4-core AMD EPYC 9R45. Every cell matches TLC's verdict, distinct states, depth, and generated states.

| Model | Distinct states | TLC (1w) | TLC (4w) | `tla-next` (1w) | `tla-next` (4w) | vs TLC (4w) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `btree/MCbtree` | 374,727 | 21.32 s | 7.13 s | 0.75 s | **0.28 s** | **25.5×** |
| `Commit` | 282,251 | 4.26 s | 2.06 s | 0.30 s | **0.12 s** | **17.2×** |
| `SimpleRegular` | 277,726 | 3.17 s | 1.96 s | 0.47 s | **0.18 s** | **10.9×** |
| `MCBakery` | 655,200 | 5.93 s | 4.23 s | 0.70 s | **0.45 s** | **9.4×** |
| `Paxos_MC` | 17,153 | 6.27 s | 2.59 s | 0.59 s | **0.29 s** | **8.9×** |
| `MCLamportMutex` | 724,274 | 9.13 s | 4.62 s | 1.59 s | **0.73 s** | **6.3×** |
| `ReadersWriters` (liveness) | 21,527 | 1.73 s | 1.40 s | 0.06 s | **0.06 s** | **23.3×** |
| `TokenRing` (liveness) | 46,656 | 1.33 s | 1.05 s | 0.09 s | **0.05 s** | **21.0×** |

Across the full 18-model suite, `tla-next` is **14.0× faster** than TLC on 1 core and **~16.0× faster** on 4 cores. On 16 cores, `mongodb/MCExactInitialSync` (9.6M distinct states) runs in **3.33 s** using 907 MB RSS vs TLC's 17.71 s and 1,748 MB. Verified against pinned TLC (`d8fb231`): **777/777** conformance models and **1,466/1,470** differential runs match byte for byte (4 known JVM-runtime differences).

## Docs

- [CLI Reference](docs/cli.md) · [JS / WASM API](docs/library.md) · [Native Prover](docs/prover.md) · [Architecture](docs/architecture.md) · [Benchmarks](docs/benchmarks.md) · [Contributing](CONTRIBUTING.md)

## Credits & License

Originally forked from [tla-ts](https://github.com/aidenybai/tla-ts) by Aiden Bai; semantics follow TLC, SANY, and `tlapm`, with built-in Rust ports of Zenon, Isabelle/TLA+, Z3, and LS4. MIT — see [LICENSE](LICENSE) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
