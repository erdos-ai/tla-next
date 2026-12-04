# Benchmarks

All benchmarks run on dedicated Depot CI runners (`depot-ubuntu-24.04-4`, `depot-ubuntu-24.04-16`, and `depot-ubuntu-24.04-64`, AMD EPYC 9R45, 16 GB / 63 GB / 252 GB RAM) at commit `fb289538` using [`js/scripts/bench-suite.ts`](../js/scripts/bench-suite.ts) and [`.depot/workflows/benchmark.yml`](../.depot/workflows/benchmark.yml).

Each round executes every checker once per model as a fresh process (startup time included). Every timed cell must match single-worker TLC's verdict, distinct states, depth, and generated states; any checker that fails, times out, or disagrees is excluded from geometric-mean ratios.

### Pinned Checkers

- **TLC (`tlc`, `tlc-auto`, `tlc:N`)**: Built from `tlaplus/tlaplus` commit `d8fb231de4e4b5d02c1b2ed1ac759c086f694021` on Temurin JDK 21 (`-Xmx4g` on 4-core runs, `-Xmx16g` on 16-core and 64-core runs).

- **`tla-ts`**: `0.0.10` on Node 24 (1 worker).

- **`tla-rs`**: `tla-checker 0.24.11` (1 worker; no parallel mode).

- **`tla-next` (`native`, `native-auto`, `native:N`)**: Native release Rust binary.


---


## Large-Model 16-Core Suite (`perf-suite.json`, 15 Models)

Median of 3 interleaved runs on `depot-ubuntu-24.04-16` (16 cores, 63 GB, TLC `-Xmx16g`, 300 s timeout, Depot run `92k4x7f9jl`). Wall seconds (`peak memory`).

| Model | Distinct states | TLC (1w) | TLC (16w) | `tla-ts` | `tla-rs` | `tla-next` (1w) | `tla-next` (16w) | vs TLC (16w) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `ExactInitialSync/MCExactInitialSync` | 9,610,407 | 99.10 s | 16.04 s (6.5 GB) | 92.07 s | >300 s | 12.43 s | **2.12 s** (879 MB) | **7.6×** |
| `transaction_commit/PaxosCommit` | 1,321,761 | 92.14 s | 9.04 s (5.7 GB) | 89.76 s | >300 s | 10.44 s | **1.27 s** (1.5 GB) | **7.1×** |
| `consistency/MCMultiNode` | 1,546,226 | 49.70 s | 5.85 s (5.7 GB) | 25.85 s | 202.26 s | 3.71 s | **0.61 s** (1.0 GB) | **9.6×** |
| `lamport_mutex/MCLamportMutex` | 724,274 | 9.38 s | 3.27 s (3.7 GB) | 12.97 s | 125.72 s | 1.80 s | **0.34 s** (300 MB) | **9.5×** |
| `btree/MCbtree` | 374,727 | 22.32 s | 3.83 s (5.5 GB) | 9.26 s | fails | 0.68 s | **0.14 s** (93 MB) | **27.6×** |
| `pcal/Detlefs` | 952,912 | 20.52 s | 4.64 s (5.6 GB) | 61.26 s | fails | 1.70 s | **0.30 s** (118 MB) | **15.5×** |
| `SimplifiedFastPaxos/FastPaxos` | 25,617 | 22.27 s | 2.53 s (5.4 GB) | 66.07 s | fails | 1.12 s | **0.19 s** (193 MB) | **13.6×** |
| `dag-consensus/TLCSailfish1` | 109,604 | 25.75 s | 2.96 s (5.6 GB) | 26.61 s | fails | 2.68 s | **0.28 s** (433 MB) | **10.4×** |
| `consensus/MCabs` | 349 | 33.59 s | 2.95 s (5.4 GB) | 93.11 s | fails | 0.21 s | **0.08 s** (168 MB) | **36.4×** |
| `GameOfLife/GameOfLife` | 65,536 | 6.95 s | 1.33 s (4.1 GB) | 11.00 s | fails | 0.82 s | **0.11 s** (234 MB) | **11.8×** |
| `braf/BufferedRandomAccessFile` | 3,316 | 29.03 s | 3.11 s (5.5 GB) | 30.63 s | fails | 1.37 s | **0.15 s** (70 MB) | **20.3×** |
| `liveness/StarkMutex` | 399,763 | 73.52 s | 12.24 s (6.0 GB) | 126.94 s | fails | 1.49 s | **0.43 s** (682 MB) | **28.3×** |
| `cf1s-folklore/cf1s_folklore` | 2,057,174 | 137.76 s | 13.31 s (6.0 GB) | 120.81 s | 178.18 s | 4.36 s | **0.88 s** (569 MB) | **15.1×** |
| `SpanningTree/SpanTreeRandom` | 65,396 | 22.96 s | 2.98 s (5.5 GB) | disagrees | fails | 0.33 s | **0.09 s** (121 MB) | **31.6×** |
| `transaction_commit/2PCwithBTM` | 1,245 | 0.36 s | 0.43 s (198 MB) | 0.19 s | fails | 0.01 s | **0.01 s** (43 MB) | **33.1×** |

**Geometric mean speedup across 15 large models:**
- `tla-next` (1w) vs TLC (1w): **20.01×** (15/15)
- `tla-next` (16w) vs TLC (16w): **16.02×** (15/15)
- `tla-next` (1w) vs TLC (16w): **3.26×** (15/15)
- `tla-next` (1w) vs `tla-ts`: **21.47×** (14/15)
- `tla-next` (1w) vs `tla-rs`: **53.82×** (3/15)

---


## 64-Core Scaling Sweep (`scaling-suite.json`, 1 to 64 Cores)

Median of 3 interleaved runs on `depot-ubuntu-24.04-64` (64 cores, 252 GB, TLC `-Xmx16g`, Depot run `g12z3ldksf`). Wall seconds.

| Model | Distinct states | Checker | 1c | 2c | 4c | 8c | 16c | 32c | 64c |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `ExactInitialSync/MCExactInitialSync` | 9,610,407 | **`tla-next`** | **12.25 s** | 8.02 s | 4.73 s | 2.88 s | 2.06 s | 1.62 s | **1.59 s** |
| | | Java TLC | 97.60 s | 57.37 s | 32.20 s | 18.32 s | 16.92 s | 16.20 s | 16.35 s |
| | | `tla-ts` | 90.89 s | — | — | — | — | — | — |
| `cf1s-folklore/cf1s_folklore` | 2,057,174 | **`tla-next`** | **3.98 s** | 2.76 s | 1.83 s | 1.11 s | 0.79 s | 0.66 s | **0.71 s** |
| | | Java TLC | 135.90 s | 69.97 s | 37.06 s | 20.20 s | 11.52 s | 7.68 s | 6.88 s |
| | | `tla-ts` | 119.17 s | — | — | — | — | — | — |
| `consistency/MCMultiNode` | 1,546,226 | **`tla-next`** | **3.47 s** | 2.22 s | 1.25 s | 0.77 s | 0.56 s | 0.56 s | **0.79 s** |
| | | Java TLC | 46.78 s | 25.27 s | 13.64 s | 7.47 s | 4.99 s | 4.35 s | 4.46 s |
| | | `tla-ts` | 25.91 s | — | — | — | — | — | — |
| `transaction_commit/PaxosCommit` | 1,321,761 | **`tla-next`** | **9.51 s** | 5.70 s | 3.11 s | 1.91 s | 1.18 s | 0.88 s | **0.85 s** |
| | | Java TLC | 91.22 s | 47.79 s | 25.34 s | 13.49 s | 7.75 s | 5.50 s | 5.12 s |
| | | `tla-ts` | 86.25 s | — | — | — | — | — | — |

Across all 4 million-state specs, **`tla-next` on 1 core beats Java TLC on 64 cores** (1.12× geometric mean).

---


## 4-Core Suite (`bench-suite.json`, 18 Models)

Median of 5 interleaved runs on `depot-ubuntu-24.04-4` (4 cores, 16 GB, TLC `-Xmx4g`, Depot run `q4sjm754zx`). Wall seconds (`CPU seconds`).

| Model | Distinct states | TLC (1w) | TLC (4w) | `tla-ts` | `tla-rs` | `tla-next` (1w) | `tla-next` (4w) | vs TLC (4w) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `benchmarks/commit` | 282,251 | 4.20 (6.03) | 2.26 (6.89) | 3.66 (4.18) | 13.88 (13.74) | 0.29 (0.29) | **0.14** (0.43) | **16.6×** |
| `benchmarks/philosophers` | 128,889 | 1.25 (2.32) | 1.00 (2.86) | 1.05 (1.44) | 6.21 (6.19) | 0.12 (0.12) | **0.07** (0.18) | **14.7×** |
| `benchmarks/queue` | 44,044 | 0.42 (1.11) | 0.45 (1.26) | 0.28 (0.54) | 0.23 (0.23) | 0.02 (0.02) | **0.02** (0.04) | **28.4×** |
| `btree/MCbtree` | 374,727 | 21.15 (24.87) | 7.44 (27.97) | 8.85 (9.87) | fails | 0.66 (0.66) | **0.26** (0.81) | **28.7×** |
| `TeachingConcurrency/SimpleRegular` | 277,726 | 3.02 (5.15) | 2.26 (6.57) | 3.05 (3.69) | 17.83 (17.82) | 0.47 (0.47) | **0.20** (0.63) | **11.0×** |
| `pcal/SyncCons` | 8,754 | 0.49 (1.34) | 0.57 (1.77) | 0.26 (0.55) | fails | 0.02 (0.02) | **0.02** (0.02) | **29.9×** |
| `transaction_commit/2PCwithBTM` | 1,245 | 0.38 (0.92) | 0.42 (1.04) | 0.19 (0.35) | fails | 0.01 (0.01) | **0.01** (0.01) | **32.0×** |
| `byihive/VoucherRedeem` | 4,199 | 0.55 (1.42) | 0.55 (1.54) | 0.33 (0.65) | 1.07 (1.07) | 0.02 (0.02) | **0.02** (0.03) | **32.2×** |
| `suite/test19` | 400,000 | 0.71 (1.64) | 0.81 (2.28) | 0.60 (0.97) | 0.60 (0.60) | 0.07 (0.07) | **0.06** (0.08) | **14.5×** |
| `Bakery-Boulangerie/MCBakery` | 655,200 | 5.94 (8.80) | 4.50 (10.49) | 8.54 (11.34) | fails | 0.62 (0.62) | **0.45** (0.73) | **10.0×** |
| `lamport_mutex/MCLamportMutex` | 724,274 | 9.34 (13.87) | 5.49 (16.55) | 12.47 (13.55) | 125.75 (125.57) | 1.52 (1.52) | **0.77** (2.59) | **7.1×** |
| `consistency/MCSingleNode` | 63,449 | 3.50 (5.47) | 1.96 (6.92) | 2.37 (3.27) | 12.51 (12.51) | 0.40 (0.40) | **0.21** (0.65) | **9.4×** |
| `Disruptor/MCDisruptor_MPMC` | 112,929 | 2.50 (3.76) | 1.33 (4.32) | 2.43 (3.00) | fails | 0.18 (0.17) | **0.10** (0.28) | **13.2×** |
| `paxos/Paxos_MC` | 17,153 | 5.70 (7.28) | 2.44 (9.02) | 7.10 (7.84) | fails | 0.46 (0.46) | **0.21** (0.73) | **11.7×** |
| `ReadersWriters/MC` | 21,527 | 1.50 (3.40) | 1.25 (3.98) | 1.73 (2.31) | fails | 0.04 (0.04) | **0.03** (0.07) | **39.1×** |
| `ewd426/TokenRing` | 46,656 | 1.26 (2.85) | 1.04 (3.22) | 1.48 (2.18) | 0.86 (0.85) | 0.09 (0.09) | **0.05** (0.11) | **19.9×** |
| `acp/ACP_SB_TLC` | 54,944 | 0.89 (2.03) | 0.82 (2.33) | 0.64 (1.03) | 3.98 (3.98) | 0.08 (0.08) | **0.04** (0.10) | **18.6×** |
| `Chameneos/Chameneos` | 34,534 | 0.72 (2.03) | 0.89 (2.82) | 0.45 (0.92) | fails | 0.04 (0.04) | **0.03** (0.08) | **29.5×** |

**Geometric mean speedup across 18 models on 4 cores:**
- `tla-next` (1w) vs TLC (1w): **14.66× wall**, **28.13× CPU** (18/18)
- `tla-next` (4w) vs TLC (4w): **18.09× wall** (18/18)
- `tla-next` (1w) vs TLC (4w): **11.19× wall** (18/18)
- `tla-next` (1w) vs `tla-ts`: **11.97× wall** (18/18)
- `tla-next` (1w) vs `tla-rs`: **29.36× wall** (10/18)

---


## 16-Core Suite (`bench-suite.json`, 18 Models)

Median of 3 interleaved runs on `depot-ubuntu-24.04-16` (16 cores, 63 GB, TLC `-Xmx16g`, Depot run `q7b71dsv22`). Wall seconds (`CPU seconds`).

| Model | Distinct states | TLC (1w) | TLC (16w) | `tla-next` (1w) | `tla-next` (16w) | vs TLC (16w) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `benchmarks/commit` | 282,251 | 4.45 (7.28) | 1.30 (10.47) | 0.32 (0.32) | **0.08** (0.61) | **16.1×** |
| `benchmarks/philosophers` | 128,889 | 1.33 (3.06) | 0.80 (5.21) | 0.12 (0.12) | **0.05** (0.28) | **16.8×** |
| `benchmarks/queue` | 44,044 | 0.45 (1.48) | 0.55 (2.46) | 0.03 (0.03) | **0.02** (0.06) | **34.5×** |
| `btree/MCbtree` | 374,727 | 22.22 (27.42) | 3.56 (42.76) | 0.67 (0.67) | **0.13** (0.98) | **26.8×** |
| `TeachingConcurrency/SimpleRegular` | 277,726 | 3.06 (5.84) | 1.40 (10.31) | 0.51 (0.51) | **0.13** (0.96) | **11.1×** |
| `pcal/SyncCons` | 8,754 | 0.46 (1.73) | 0.72 (5.93) | 0.02 (0.02) | **0.02** (0.02) | **35.8×** |
| `transaction_commit/2PCwithBTM` | 1,245 | 0.38 (1.20) | 0.43 (1.94) | 0.01 (0.01) | **0.01** (0.01) | **33.5×** |
| `byihive/VoucherRedeem` | 4,199 | 0.49 (1.63) | 0.50 (2.78) | 0.02 (0.02) | **0.02** (0.06) | **21.7×** |
| `suite/test19` | 400,000 | 0.82 (2.74) | 0.86 (3.61) | 0.07 (0.07) | **0.05** (0.10) | **18.4×** |
| `Bakery-Boulangerie/MCBakery` | 655,200 | 6.15 (10.23) | 4.08 (15.34) | 0.62 (0.62) | **0.38** (0.99) | **10.6×** |
| `lamport_mutex/MCLamportMutex` | 724,274 | 9.76 (15.63) | 3.29 (26.53) | 1.72 (1.72) | **0.36** (3.64) | **9.1×** |
| `consistency/MCSingleNode` | 63,449 | 3.91 (7.86) | 1.53 (14.95) | 0.43 (0.43) | **0.17** (0.95) | **9.3×** |
| `Disruptor/MCDisruptor_MPMC` | 112,929 | 2.59 (4.52) | 1.03 (7.15) | 0.18 (0.18) | **0.08** (0.50) | **13.1×** |
| `paxos/Paxos_MC` | 17,153 | 6.18 (8.50) | 1.60 (17.46) | 0.54 (0.53) | **0.12** (1.22) | **13.2×** |
| `ReadersWriters/MC` | 21,527 | 1.60 (4.32) | 1.31 (8.08) | 0.05 (0.05) | **0.04** (0.13) | **31.2×** |
| `ewd426/TokenRing` | 46,656 | 1.27 (3.37) | 1.03 (5.83) | 0.09 (0.09) | **0.06** (0.23) | **16.3×** |
| `acp/ACP_SB_TLC` | 54,944 | 0.94 (2.64) | 0.88 (7.07) | 0.08 (0.08) | **0.04** (0.15) | **24.5×** |
| `Chameneos/Chameneos` | 34,534 | 0.76 (2.82) | 1.14 (11.12) | 0.05 (0.05) | **0.03** (0.12) | **36.9×** |

**Geometric mean across all 18 models on 16 cores:** `tla-next` (1w) is **14.25× faster** than TLC (1w) and **9.02× faster** than TLC (16w); `tla-next` (16w) is **18.89× faster** than TLC (16w).

---


## Reproducing Benchmarks

Reproduce any of the suites above on Depot CI:

```shell
# 4-core suite (18 models)
depot ci dispatch --repo erdos-ai/tla-next --workflow benchmark.yml --ref main \
  --input runner=depot-ubuntu-24.04-4 --input suite=bench-suite.json --input runs=5 \
  --input checkers=tlc,tlc-auto,tla-ts,tla-rs,native,native-auto --input tlc_xmx=4g

# 16-core large suite (15 models)
depot ci dispatch --repo erdos-ai/tla-next --workflow benchmark.yml --ref main \
  --input runner=depot-ubuntu-24.04-16 --input suite=perf-suite.json --input runs=3 \
  --input checkers=tlc,tlc-auto,tla-ts,tla-rs,native,native-auto --input tlc_xmx=16g

# 64-core scaling sweep (1 to 64 cores)
depot ci dispatch --repo erdos-ai/tla-next --workflow benchmark.yml --ref main \
  --input runner=depot-ubuntu-24.04-64 --input suite=scaling-suite.json --input runs=3 \
  --input checkers=tlc:1,tlc:2,tlc:4,tlc:8,tlc:16,tlc:32,tlc:64,tla-ts,native:1,native:2,native:4,native:8,native:16,native:32,native:64 \
  --input tlc_xmx=16g

# Compare a branch against main on one runner
depot ci dispatch --repo erdos-ai/tla-next --workflow compare.yml --ref <branch> \
  --input base=main --input runs=7
```
