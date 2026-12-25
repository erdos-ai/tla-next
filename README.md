# tla-next

A fast, drop-in replacement for TLC and the rest of the TLA+ tools, written in Rust. No JVM.

[CLI](https://github.com/erdos-ai/tla-next/blob/main/docs/cli.md) | [JS / WASM](https://github.com/erdos-ai/tla-next/blob/main/docs/library.md) | [Prover](https://github.com/erdos-ai/tla-next/blob/main/docs/prover.md) | [Benchmarks](https://github.com/erdos-ai/tla-next/blob/main/docs/benchmarks.md) | [Architecture](https://github.com/erdos-ai/tla-next/blob/main/docs/architecture.md) | [Releases](https://github.com/erdos-ai/tla-next/releases)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/erdos-ai/tla-next/main/docs/assets/bench-hero-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/erdos-ai/tla-next/main/docs/assets/bench-hero-light.svg" />
  <img alt="tla-next versus Java TLC: time to model check six specifications on 16 cores, with peak memory" src="https://raw.githubusercontent.com/erdos-ai/tla-next/main/docs/assets/bench-hero-dark.svg" width="100%" />
</picture>

Across 15 large models, `tla-next` is **20.0×** faster than Java TLC on one core and **16.0×** faster on 16 (geometric mean). One core of `tla-next` is **3.3×** faster than TLC on 16.

## Highlights

- **One binary for the whole toolchain.** TLC, TLAPS (`tlapm`), SANY, PlusCal, TLATeX, the REPL, the debugger, and distributed checking. Same flags, same exit codes, same output.
- **Checked against TLC.** Against pinned TLC (`d8fb231`), 777 of 777 conformance specs reach the same verdict, state counts, depth, and trace length, and 1,466 of 1,470 differential runs print the same output byte for byte. The other 4 are [known differences](https://github.com/erdos-ai/tla-next/blob/main/tests/conformance/known-differences.json) in two specs, where TLC overflows the Java stack or prints its own install path.
- **Provers built in.** Zenon, Isabelle/TLA+, SMT, and LS4 are compiled into the binary. Nothing else to install.
- **A fraction of the memory.** Uses 93 MB–1.5 GB where Java TLC takes 5.5–6.5 GB on the same models.
- **Zero dependencies.** Rust `std` only, no third-party crates, no runtime npm dependencies.
- **Runs everywhere.** Native binaries for Linux, macOS, and Windows, a Node and Bun addon, and WebAssembly for the browser.

## Install

```shell
# Run it without installing
npx tla-next Spec.tla        # or: bunx tla-next Spec.tla

# Install the CLI
npm install -g tla-next      # or: bun add -g tla-next

# Or grab the standalone binary (no Node, Bun, or JVM)
curl -fsSL https://github.com/erdos-ai/tla-next/releases/latest/download/tla-next-v0.5.0-linux-x64-gnu.tar.gz | tar -xz tla-next
```

Prebuilt binaries for Linux, macOS, and Windows are on the [releases page](https://github.com/erdos-ai/tla-next/releases/latest).

## Usage

```shell
tla-next Spec.tla                 # model check
tla-next tlapm Proofs.tla         # check TLAPS proofs
tla-next pcal.trans Algo.tla      # translate PlusCal
tla-next tla2sany.SANY Spec.tla   # parse and level-check
```

Scripts that call `java -cp tla2tools.jar ...` keep working: replace that prefix with `tla-next`.

### From JavaScript

The same checker and prover run in-process in Node, Bun, and the browser.

```ts
import { check, prove } from "tla-next";

const res = await check({
  source: `---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Bounded == x < 3
====`,
  config: "INIT Init\nNEXT Next\nINVARIANT Bounded",
  workers: 4,
});

res.status; // "invariant-violation"
res.violations[0].states.map((s) => s.variables.x.text); // ["0", "1", "2", "3"]

const proof = await prove({
  source: "---- MODULE Id ----\nTHEOREM \\A x : x = x\nOBVIOUS\n====",
});
proof.obligations[0].status; // "proved"
```

## Scaling

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/erdos-ai/tla-next/main/docs/assets/bench-scaling-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/erdos-ai/tla-next/main/docs/assets/bench-scaling-light.svg" />
  <img alt="Wall time versus core count for tla-next and Java TLC on MongoDB initial sync from 1 to 64 cores" src="https://raw.githubusercontent.com/erdos-ai/tla-next/main/docs/assets/bench-scaling-dark.svg" width="100%" />
</picture>

Every run starts a fresh process, so startup is included, and each result is checked against TLC: same verdict, same distinct and generated state counts, same depth. On 64 cores, `tla-next` checks MongoDB initial sync (9.6M states) in **1.59 s** — and a single core (**12.3 s**) beats Java TLC on all 64 cores (**16.4 s**). Full tables across 4, 16, and 64 cores and the commands to reproduce them are in [`docs/benchmarks.md`](https://github.com/erdos-ai/tla-next/blob/main/docs/benchmarks.md).

## Compatibility

| Tool | Command | Covers |
| --- | --- | --- |
| **TLC** (`tlc2.TLC`) | `tla-next Spec.tla` | BFS, `-simulate`, `-dfid`, liveness, symmetry, `-dumpTrace` |
| **TLAPS** (`tlapm`) | `tla-next tlapm Module.tla` | Zenon, Isabelle/TLA+, SMT and LS4 in-process, `.tlacache` |
| **SANY** (`tla2sany.SANY`) | `tla-next tla2sany.SANY Mod.tla` | Parser, level checker, `XMLExporter` |
| **PlusCal** (`pcal.trans`) | `tla-next pcal.trans Algo.tla` | C-syntax and P-syntax |
| **REPL and debugger** | `tla-next tlc2.REPL` / `-debugger` | Expression REPL, VS Code debugger (DAP) |
| **TLATeX and distributed** | `tla-next tla2tex.TLA` / `TLCServer` | LaTeX typesetter, distributed coordinator and workers |

## Credits and license

Forked from [tla-ts](https://github.com/aidenybai/tla-ts) by Aiden Bai. Semantics follow upstream [TLC and SANY](https://github.com/tlaplus/tlaplus) and [`tlapm`](https://github.com/tlaplus/tlapm); the provers are Rust ports of Zenon, Isabelle/TLA+, Z3, and LS4.

MIT. Four files ported from OCaml are LGPL-2.1 with the OCaml linking exception. See [LICENSE](https://github.com/erdos-ai/tla-next/blob/main/LICENSE) and [THIRD_PARTY_NOTICES.md](https://github.com/erdos-ai/tla-next/blob/main/THIRD_PARTY_NOTICES.md).
