#!/bin/sh
# Builds, tests and packs the native engine's musl platform package for this machine's CPU, on
# Alpine: run it in an Alpine container with the repository at /repo. It installs Bun's musl build
# and Rust's musl toolchain, runs the crates' tests when asked, builds the package with
# platform-packages.ts, runs the native unit tests with the addon, runs install-test, which installs
# the packed packages with npm and needs "native: complete" under Node and Bun, and packs the
# package into /repo/platform-packages.
set -eu

case "$(uname -m)" in
  x86_64)
    bun_package=@oven/bun-linux-x64-musl
    rustup_target=x86_64-unknown-linux-musl
    rustup_sha256=e6599a1c7be58a2d8eaca66a80e0dc006d87bbcf780a58b7343d6e14c1605cb2
    test_rustflags_var=CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_RUSTFLAGS
    test_rustflags="-C target-cpu=x86-64-v2 -C target-feature=-crt-static -C link-arg=-fuse-ld=lld"
    ;;
  aarch64)
    bun_package=@oven/bun-linux-aarch64-musl
    rustup_target=aarch64-unknown-linux-musl
    rustup_sha256=a97c8f56d7462908695348dd8c71ea6740c138ce303715793a690503a94fc9a9
    test_rustflags_var=CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_RUSTFLAGS
    test_rustflags="-C target-feature=-crt-static -C link-arg=-fuse-ld=lld"
    ;;
  *)
    echo "alpine-package: no musl package for $(uname -m)" >&2
    exit 1
    ;;
esac

apk add --no-cache bash build-base curl git nodejs npm

tools=$(mktemp -d)
(cd "$tools" && npm pack --silent "$bun_package@1.5.0" && tar -xzf ./*.tgz)
export PATH="$tools/package/bin:$HOME/.cargo/bin:$PATH"

curl --fail --silent --show-error --location --retry 5 --output "$tools/rustup-init" \
  "https://static.rust-lang.org/rustup/archive/1.28.2/$rustup_target/rustup-init"
echo "$rustup_sha256  $tools/rustup-init" | sha256sum -c -
chmod +x "$tools/rustup-init"
# The toolchain comes from rust-toolchain.toml at the repository root.
"$tools/rustup-init" -y --quiet --profile minimal --default-toolchain none

git config --global --add safe.directory /repo
cd /repo
bun install --frozen-lockfile --ignore-scripts
rustup toolchain install
# The crates' tests run when CRATE_TESTS is true: in Verification on arm64 on pushes to main, which
# every release waits for (Verification's Cargo Test runs them on x64). Optimized lightly without debug
# symbols or incremental build files, and linked with lld, they build and run much faster.
if [ "${CRATE_TESTS:-}" = true ]; then
  apk add --no-cache lld
  env \
    CARGO_PROFILE_TEST_DEBUG=0 \
    CARGO_PROFILE_TEST_INCREMENTAL=false \
    CARGO_PROFILE_TEST_OPT_LEVEL=1 \
    "$test_rustflags_var=$test_rustflags" \
    cargo test --locked
fi
cd js
bun scripts/platform-packages.ts build
bun run build
addon="$PWD/npm/linux-$(node -p process.arch)-musl/tla-next-engine.node"
TLA_NEXT_ENGINE_ADDON="$addon" bun test tests/unit/native.test.ts tests/unit/native-search.test.ts \
  tests/unit/engine-store.test.ts tests/unit/engine-fingerprints.test.ts
bun scripts/platform-packages.ts install-test
bun scripts/platform-packages.ts pack /repo/platform-packages
