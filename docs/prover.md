# Native Proof Checker (`tlapm`)

`tla-next tlapm` (and the `prove()` JS API) is a self-contained Rust implementation of the TLA+ Proof System (`tlapm`). Unlike upstream `tlapm`, it requires **no OCaml runtime, no external Z3 binary, no Zenon binary, no Isabelle/HOL image, and no LS4 binary**.

```shell
tla-next tlapm Module.tla
tla-next tlapm --threads 4 --strict Module.tla
```

---

## Architecture

Proof checking runs through a multi-crate Rust pipeline inside [`crates/prover/`](../crates/prover):

1. **Parsing & Obligation Extraction (`prove-obligations`)**
   - Parses structured hierarchical TLA+ proofs (`BY`, `OBVIOUS`, `OMITTED`, `SUFFICES`, `HAVE`, `TAKE`, `WITNESS`, `PICK`, `CASE`, `QED`, `USE`, `HIDE`, `DEFINE`, `NEW`, pragmas, and `INSTANCE` proofs).
   - Decomposes proofs into leaf obligations, normalizes/flattens sequents, and computes exact `tlapm`-compatible obligation fingerprints.
2. **Backend Orchestration & Caching (`tla-next-prover`)**
   - Manages method dispatch (`SMT`, `Zenon`, `Isabelle`, `LS4`, `Spass`, `Auto`, `Blast`, `Force`, `SimpleArithmetic`, `ExpandENABLED`, `Cdot`, `AutoUSE`), per-backend timeouts/step limits, parallel worker pools, and `.tlacache/<Module>.tlaps/fingerprints` OCaml-marshal-compatible caching.
3. **Zero-Dependency Native Backends**
   - **SMT (`prove-smt` + `prove-solver` + `prove-num`)** — native CDCL SAT solver, congruence closure (EUF), linear integer/real arithmetic (LIA/LRA), nonlinear real arithmetic (NLSAT), quantifier instantiation / MBQI, and Z3-compatible tactic pipeline.
   - **Zenon (`prove-zenon`)** — native port of the Zenon first-order tableau theorem prover with TLA+ set/function/record/tuple rules and Isar proof-script emission.
   - **Isabelle/TLA+ (`prove-isabelle`)** — native Rust port of Isabelle's Pure kernel, higher-order unification, simplifier, `blast`/`auto`/`force` tactics, and Isar proof certification (used to verify Zenon's generated proofs and direct `Isa` steps).
   - **Propositional Temporal Logic (`prove-ptl`)** — native port of the LS4 temporal logic prover for `PTL` obligations (`[]`, `<>`, fairness, action steps).
   - **Decision Budgeting (`prove-decide`)** — deterministic step counting, deadlines, and cancellation tokens shared across all backends (and WebAssembly).

---

## Fingerprint Cache Compatibility

`tla-next tlapm` reads and writes the same `.tlacache/<Module>.tlaps/fingerprints` binary format as upstream OCaml `tlapm`, supporting `--cache-dir`, `--nofp`, `--nofpl`, `--cleanfp`, `--safefp`, `--usefp`, `--printfp`, `--erasefp`, and `TLAPM_CACHE_DIR`.

---

## Verification & Conformance

Every prover crate carries dedicated unit and recorded-oracle tests verified in CI against recordings captured from upstream `tlapm` (`b91fb6c4`) with its pinned Zenon, Z3, Isabelle, and LS4 backends:

- `cargo test --locked -p prove-obligations -p tla-next-prover -p prove-zenon -p prove-isabelle -p prove-smt -p prove-ptl -p prove-solver -p prove-num -p prove-decide`
- `cargo test --locked -p tla-next-cli --test tlapm --test upstream_tlapm`
- `.depot/workflows/record-tlapm.yml` regenerates reference recordings directly from upstream `tlaplus/tlapm`.
