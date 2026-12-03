# Benchmarks

All benchmarks run on dedicated Depot CI runners (`depot-ubuntu-24.04-4` and `depot-ubuntu-24.04-16`, AMD EPYC 9R45, 16 GB and 63 GB RAM) using [`js/scripts/bench-suite.ts`](../js/scripts/bench-suite.ts) and [`.depot/workflows/benchmark.yml`](../.depot/workflows/benchmark.yml).

Each round executes every checker once per model as a fresh process (startup time included). Every timed cell must match single-worker TLC's verdict, distinct states, depth, and generated states; any checker that fails, times out, or disagrees is excluded from geometric-mean ratios.

### Pinned Checkers
- **TLC (`tlc`, `tlc-auto`)**: Built from `tlaplus/tlaplus` commit `d8fb231de4e4b5d02c1b2ed1ac759c086f694021` on Temurin JDK 21 (1 worker and 1 worker per core).
- **`tla-ts`**: `0.0.10` on Node 24 (1 worker).
- **`tla-rs`**: `tla-checker 0.24.11` built with Rust `1.99.1` (1 worker; no parallel mode).
- **`tla-next` (`native`, `native-auto`)**: Native release Rust binary (`-workers 1` and `-workers auto`).

---

## 4-Core Suite (18 Models)

Median of 5 interleaved runs on `depot-ubuntu-24.04-4` (4 cores, 16 GB). Wall seconds (`CPU seconds`).

| Model | Distinct states | TLC (1w) | TLC (4w) | `tla-ts` | `tla-rs` | `tla-next` (1w) | `tla-next` (4w) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `benchmarks/commit` | 282,251 | 4.26 (5.89) | 2.06 (6.29) | 3.74 (4.22) | 14.59 (14.58) | 0.30 (0.30) | **0.12** (0.41) |
| `benchmarks/philosophers` | 128,889 | 1.24 (2.32) | 0.92 (2.54) | 1.08 (1.45) | 6.66 (6.66) | 0.11 (0.11) | **0.06** (0.15) |
| `benchmarks/queue` | 44,044 | 0.44 (1.15) | 0.46 (1.22) | 0.28 (0.55) | 0.29 (0.29) | 0.02 (0.02) | **0.01** (0.03) |
| `btree/MCbtree` | 374,727 | 21.32 (24.89) | 7.13 (26.83) | 9.03 (10.02) | fails | 0.75 (0.75) | **0.28** (0.93) |
| `TeachingConcurrency/SimpleRegular` | 277,726 | 3.17 (5.08) | 1.96 (5.55) | 3.09 (3.66) | 18.74 (18.73) | 0.47 (0.47) | **0.18** (0.61) |
| `pcal/SyncCons` | 8,754 | 0.49 (1.29) | 0.49 (1.36) | 0.25 (0.52) | fails | 0.02 (0.02) | **0.02** (0.02) |
| `transaction_commit/2PCwithBTM` | 1,245 | 0.38 (0.92) | 0.39 (0.96) | 0.19 (0.34) | fails | 0.01 (0.01) | **0.01** (0.01) |
| `byihive/VoucherRedeem` | 4,199 | 0.54 (1.37) | 0.49 (1.38) | 0.31 (0.63) | 1.06 (1.06) | 0.02 (0.02) | **0.02** (0.02) |
| `suite/test19` | 400,000 | 0.65 (1.45) | 0.64 (1.68) | 0.52 (0.80) | 0.59 (0.59) | 0.08 (0.08) | **0.05** (0.08) |
| `Bakery-Boulangerie/MCBakery` | 655,200 | 5.93 (8.75) | 4.23 (9.54) | 8.14 (10.49) | fails | 0.70 (0.70) | **0.45** (0.77) |
| `lamport_mutex/MCLamportMutex` | 724,274 | 9.13 (13.01) | 4.62 (14.09) | 11.94 (12.75) | 125.49 (125.45) | 1.59 (1.59) | **0.73** (2.70) |
| `ccf/consistency/MCSingleNode` | 63,449 | 3.40 (5.45) | 1.75 (6.12) | 2.45 (3.34) | 13.08 (13.08) | 0.41 (0.41) | **0.21** (0.68) |
| `Disruptor/MCDisruptor_MPMC` | 112,929 | 2.39 (3.52) | 1.19 (3.81) | 2.30 (2.84) | fails | 0.18 (0.17) | **0.16** (0.21) |
| `summerset/paxos/Paxos_MC` | 17,153 | 6.27 (8.11) | 2.59 (9.54) | 8.02 (8.88) | fails | 0.59 (0.59) | **0.29** (1.00) |
| `ReadersWriters/MC` (liveness) | 21,527 | 1.73 (3.83) | 1.40 (4.41) | 1.99 (2.63) | fails | 0.06 (0.06) | **0.06** (0.08) |
| `ewd426/TokenRing` (liveness) | 46,656 | 1.33 (2.94) | 1.05 (3.30) | 1.43 (2.09) | 0.92 (0.92) | 0.09 (0.09) | **0.05** (0.11) |
| `acp/ACP_SB_TLC` | 54,944 | 0.81 (1.85) | 0.71 (2.04) | 0.62 (0.94) | 4.00 (4.00) | 0.07 (0.07) | **0.04** (0.09) |
| `Chameneos/Chameneos` | 34,534 | 0.69 (1.93) | 0.72 (2.23) | 0.42 (0.86) | fails | 0.04 (0.04) | **0.03** (0.06) |

**Geometric mean speedup of `tla-next` (1w) across completed models:**
- vs TLC (1w): **13.98× wall**, **26.49× CPU** (18/18)
- vs TLC (4w): **9.75× wall**, **29.05× CPU** (18/18)
- vs `tla-ts`: **11.30× wall**, **16.33× CPU** (18/18)
- vs `tla-rs`: **30.97× wall**, **31.13× CPU** (10/18)
- `tla-next` (4w) vs `tla-next` (1w): **1.64× faster wall** (`0.61×` time), i.e., **~16.0× faster than 4-worker TLC**

---

## 16-Core Suite (18 Models)

Median of 3 interleaved runs on `depot-ubuntu-24.04-16` (16 cores, 63 GB). Wall seconds (`CPU seconds`).

| Model | Distinct states | TLC (1w) | TLC (16w) | `tla-next` (1w) | `tla-next` (16w) | Speedup vs TLC (16w) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `btree/MCbtree` | 374,727 | 21.71 (27.15) | 3.23 (38.52) | 0.72 (0.72) | **0.15** (1.13) | **21.5×** |
| `benchmarks/commit` | 282,251 | 3.92 (6.42) | 1.28 (9.02) | 0.28 (0.28) | **0.07** (0.59) | **18.3×** |
| `ReadersWriters/MC` | 21,527 | 1.35 (3.54) | 0.94 (5.78) | 0.06 (0.06) | **0.05** (0.12) | **18.8×** |
| `ewd426/TokenRing` | 46,656 | 1.15 (3.01) | 0.84 (4.81) | 0.09 (0.09) | **0.05** (0.22) | **16.8×** |
| `Bakery-Boulangerie/MCBakery` | 655,200 | 5.94 (10.71) | 3.94 (15.47) | 0.62 (0.62) | **0.34** (0.86) | **11.6×** |
| `TeachingConcurrency/SimpleRegular` | 277,726 | 2.90 (5.33) | 1.30 (8.98) | 0.44 (0.44) | **0.12** (0.94) | **10.8×** |
| `summerset/paxos/Paxos_MC` | 17,153 | 5.62 (7.63) | 1.30 (14.75) | 0.50 (0.50) | **0.14** (1.32) | **9.3×** |
| `lamport_mutex/MCLamportMutex` | 724,274 | 8.82 (14.36) | 2.87 (21.80) | 1.54 (1.54) | **0.34** (3.61) | **8.4×** |
| `ccf/consistency/MCSingleNode` | 63,449 | 3.43 (6.37) | 1.05 (9.76) | 0.40 (0.40) | **0.18** (1.50) | **5.8×** |
| `Disruptor/MCDisruptor_MPMC` | 112,929 | 2.31 (4.14) | 0.82 (5.98) | 0.17 (0.17) | **0.17** (0.29) | **4.8×** |

**Geometric mean across all 18 models on 16 cores:** `tla-next` (1w) is **13.48× faster** than TLC (1w) and **7.89× faster** than TLC (16w); `tla-next` (16w) is **1.85× faster** than `tla-next` (1w) (**~14.6× faster than 16-worker TLC**).

---

## Large-Model 16-Core Suite (`perf-suite.json`)

Median of 3 runs on `depot-ubuntu-24.04-16` (16 cores, 63 GB, 300 s timeout):

| Model | Distinct states | TLC (1w) | TLC (16w) | `tla-ts` | `tla-rs` | `tla-next` (1w) | `tla-next` (16w) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `mongodb/MCExactInitialSync` | 9,610,407 | 98.33 s | 17.71 s | 93.81 s | >300 s | 13.45 s | **3.33 s** |
| `cf1s-folklore/cf1s_folklore` | 2,057,174 | 134.47 s | 13.39 s | 116.34 s | 167.90 s | 6.53 s | **2.71 s** |
| `ccf/consistency/MCMultiNode` | 1,546,226 | 48.29 s | 5.80 s | 24.82 s | 195.92 s | 4.57 s | **0.92 s** |
| `transaction_commit/PaxosCommit` | 1,321,761 | 93.60 s | 9.88 s | 88.13 s | >300 s | 23.43 s | **4.59 s** |
| `pcal/Detlefs` | 952,912 | 19.34 s | 4.31 s | 54.40 s | fails | 1.84 s | **0.54 s** |
| `StarkMutex` (liveness) | 399,763 | 72.60 s | 10.06 s | 120.09 s | fails | 3.12 s | **1.62 s** |
| `dag-consensus/TLCSailfish1` | 109,604 | 27.32 s | 3.00 s | 27.99 s | fails | 3.89 s | **0.49 s** |
| `SimplifiedFastPaxos/FastPaxos` | 25,617 | 21.68 s | 2.21 s | 63.91 s | fails | 1.44 s | **1.43 s** |
| `ccf/consensus/MCabs` | 349 | 34.55 s | 3.49 s | 92.33 s | fails | 10.34 s | 10.40 s |

Memory footprint on `mongodb/MCExactInitialSync`: **907 MB** RSS for `tla-next` vs **1,748 MB** for TLC.

---

## Reproducing Benchmarks

Always measure performance changes on Depot CI (`benchmark.yml` or `compare.yml`) rather than a developer laptop:

```shell
# Full 4-core suite on Depot
depot ci dispatch --repo erdos-ai/tla-next --workflow benchmark.yml --ref main \
  --input runs=5 --input checkers=tlc,tlc-auto,tla-ts,tla-rs,native,native-auto

# Compare a branch against main on one runner
depot ci dispatch --repo erdos-ai/tla-next --workflow compare.yml --ref <branch> \
  --input base=main --input runs=7
```
