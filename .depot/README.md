# CI Workflows

Linux verification, parity, benchmarking, and corpus recording run on Depot CI (`.depot/workflows/`). macOS (arm64 and x64 under Rosetta) and Windows x64 verification run on GitHub Actions (`.github/workflows/platforms.yml`), and releases run on GitHub Actions (`.github/workflows/release.yml`) using npm Trusted Publishing (OIDC) and GitHub Releases.

- `workflows/verification.yml` builds, typechecks, lints, tests and scans the
  history for credentials on every pull request and push to `main`. It holds no
  credential. Its Gate job reports `Verification / Gate`, the check a `main`
  ruleset should require. Depot CI doesn't run pull requests from forks yet.
  Pushes to `main` also run what a pull request leaves out: recursion too deep
  for the engine, Alpine x64 unless its packaging changed, and Alpine arm64's
  crate tests.
- `workflows/parity.yml` compares TLA Next against recorded TLC output across
  the conformance corpora (`workflow_dispatch` and pushes to `main` that change
  more than prose).
- `workflows/compare.yml` benchmarks a branch against `main` on one machine
  (`workflow_dispatch`).
- `workflows/benchmark.yml` times TLA Next against other TLA+ model checkers,
  by hand or weekly, never on a pull request ("Benchmark" below).
- `workflows/record-tlc.yml` and `workflows/record-tlapm.yml` record reference
  outputs from pinned TLC and `tlapm` builds (`workflow_dispatch`).
- `.github/workflows/platforms.yml` builds, tests, and packs the macOS (arm64
  and x64) and Windows x64 platform packages on pushes to `main` and on
  `workflow_dispatch`.
- `.github/workflows/release.yml` builds and tests all seven targets (Linux
  x64/arm64 glibc and musl, macOS arm64/x64, Windows x64) plus the WebAssembly
  fallback on GitHub-hosted runners, publishes `tla-next` and its seven
  `@erdos-ai/tla-next-*` platform packages to npm via OIDC Trusted Publishing
  with automatic SLSA provenance, and attaches standalone native `tla-next`
  binaries + `SHA256SUMS.txt` + build provenance attestations to a GitHub
  Release. It publishes only a commit on `main` that passed Verification, Parity
  and Platforms (`scripts/ci/release-ready.sh`), waiting for them when the tag
  lands first. A commit that changes only prose counts the Parity result of the
  code it carries. Parity by hand with a `filter` also reports these checks, so
  don't filter one on a commit you mean to release.

Tools come from `scripts/ci/bootstrap.sh`, pinned by URL and sha256, not from
setup actions. Only `actions/checkout`, `actions/upload-artifact`,
`actions/download-artifact`, and `actions/attest-build-provenance` are used,
pinned to full SHAs.

## Releasing

1. Bump `version` in `js/package.json` in a pull request and merge it to `main`.
2. Push a matching tag `v<version>` (or trigger `.github/workflows/release.yml`
   via `workflow_dispatch`; pass `dry_run=true` to test all seven builds without
   publishing):

```bash
git tag v0.4.0 && git push origin v0.4.0
```

A version that has a GitHub Release is never replaced: the workflow stops before
it publishes anything. It also stops if the version's tag names another commit.

npm versions are permanent: one that is published can't be reused, and can
be unpublished only within 72 hours.

## Credentials (npm Trusted Publishing / OIDC)

Steady-state releases require **zero stored npm tokens or secrets**.

The `publish` job in `.github/workflows/release.yml` runs on a standard
GitHub-hosted runner in the `npm` GitHub Environment with `id-token: write`.
npm CLI (bundled with Node 24) automatically exchanges GitHub's short-lived
OIDC token and attaches a SLSA build provenance attestation.

### One-time bootstrap for the first publish

npmjs.com only allows binding a Trusted Publisher after a package exists:

1. Create a GitHub Environment named `npm` on `erdos-ai/tla-next` (restricting
   deployments to `main` and `v*` tags).
2. Temporarily add a short-lived granular `NPM_TOKEN` secret to the `npm`
   environment (with read/write access to `tla-next` and `@erdos-ai/*`), then
   run `.github/workflows/release.yml` for the initial release.
3. On npmjs.com, open **Settings → Trusted Publisher** for `tla-next` and each
   of the seven `@erdos-ai/tla-next-*` packages and bind:
   - **Provider:** GitHub Actions
   - **Owner:** `erdos-ai`
   - **Repository:** `tla-next`
   - **Workflow filename:** `release.yml`
   - **Environment:** `npm`
4. Delete the `NPM_TOKEN` secret from GitHub, revoke the bootstrap token on
   npmjs.com, and set each package's publishing access to **"Require two-factor
   authentication and disallow tokens"**.

## Benchmark

`workflows/benchmark.yml` runs `js/scripts/bench-suite.ts` on
one `depot-ubuntu-24.04-4` machine (4 CPUs, 16 GB): the three specs in
`benchmarks/` and fifteen models from the pinned corpora, 1
thousand to 724 thousand distinct states, listed in `js/scripts/bench-suite.json`. Those run
with `-nowarning`; the models of `bench-default.json` run as a user does by default, with
TLC's warnings on. The checkers:

| Checker | What runs | Pinned by |
| --- | --- | --- |
| `tlc`, `tlc-auto` | TLC 1.8.0 on Temurin JDK 21, one worker and one per core | `TLC_COMMIT` in the workflow; Ant and the JDK in `bootstrap.sh` |
| `tla-ts` | tla-ts 0.0.10 under Node | `scripts/ci/tla-ts/package-lock.json` |
| `tla-rs` | tla-rs 0.24.11 (crate `tla-checker`), built with Rust 1.99.1 | the workflow's `cargo install --locked`; Rust in `bootstrap.sh` |
| `native`, `native-auto` | TLA Next's native Rust binary (`target/release/tla-next`), one worker and one per core | |
| `tla-next` | TLA Next's standalone Bun executable (`js/dist/tla-next`), embedding the native engine | |
| `tla-next-aot` | TLA Next compiled ahead of time by Bun (`build-binary.ts --aot`), embedding the native engine | the Bun canary in `bootstrap.sh` (`bun-canary`) |
| `tla-next-node` | `js/dist/cli.js` under Node, as an npm user runs it | |
| `tla-next-bun` | `js/dist/cli.js` under Bun, off by default | |

TLC 1.8.0 is a pre-release whose jar is rebuilt nightly, so it can't be pinned
by checksum. The workflow builds it with Ant from the `tlaplus/tlaplus` commit
in `TLC_COMMIT` instead. TLC 1.7.4, the last fixed release, starts slower and
can't read the `ALIAS` in TokenRing's config.

Each round runs every checker once on a model before the next round, and every
run is a fresh process, so wall time includes startup. The table gives the
median wall time with the CPU time and the fastest and slowest run. A checker's
verdict, distinct states, depth (except TLC on every core, whose workers can
report a deeper level than its search reached) and generated states (except
tla-rs, which counts transitions) must match TLC's on one worker; one that disagrees, fails or
times out says so in its cell, takes no more runs on that model and is left out
of the speedups. The run fails only when TLA Next fails or disagrees, or when
TLC fails on a model with no recorded TLC result (`expected.json`) to check
against.

Run it by hand from the Depot dashboard or with
`depot ci dispatch --repo erdos-ai/tla-next --workflow benchmark.yml --ref main`
and its inputs as repeated `--input key=value`: `runs`, `filter`, `checkers`,
`suite`, `runner`, and `timeout`. The run's summary has the
table, and its artifact the JSON with every run. A full run takes about half
an hour.

To bump a checker, change its pin (`TLC_COMMIT`, the lockfile, the crate
version, or a URL and sha256 in `bootstrap.sh`) and run the benchmark once by
hand.
