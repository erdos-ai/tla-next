import { spawnSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";

import { ADDON_FILE, WASM_FILE } from "../src/engine/native";
import { NPM_DIRECTORY, PLATFORMS } from "./platform-packages";

const PACKAGE_DIRECTORY = join(import.meta.dirname, "..");
const REPO_ROOT = join(PACKAGE_DIRECTORY, "..");
// The ahead-of-time executable embeds a file at its path from the package, and fails to build
// (CorruptedCompiledProgram) when an entry it embeds there is also on disk, as dist's are, so the
// addon and the entries go in a directory of their own.
const EMBEDDED_DIRECTORY = "dist/embedded";

const addonPath = join(PACKAGE_DIRECTORY, EMBEDDED_DIRECTORY, ADDON_FILE);
const wasmPath = join(PACKAGE_DIRECTORY, EMBEDDED_DIRECTORY, WASM_FILE);
mkdirSync(dirname(addonPath), { recursive: true });
const builtAddon = PLATFORMS.filter(
  (platform) => platform.os === process.platform && platform.cpu === process.arch,
)
  .map((platform) => join(NPM_DIRECTORY, platform.name, ADDON_FILE))
  .find((path) => existsSync(path));
const builtWasm = [join(PACKAGE_DIRECTORY, "dist", WASM_FILE)].find((path) => existsSync(path));
rmSync(addonPath, { force: true });
rmSync(wasmPath, { force: true });
const engine =
  builtAddon !== undefined
    ? { from: builtAddon, to: addonPath }
    : builtWasm !== undefined
      ? { from: builtWasm, to: wasmPath }
      : undefined;
if (engine === undefined) {
  console.error("No native engine is built for this platform, so the executable goes without it");
} else {
  if (builtAddon === undefined) {
    console.error("No addon is built for this platform, so the executable embeds the WebAssembly");
  }
  copyFileSync(engine.from, engine.to);
}

const isAheadOfTime = process.argv.includes("--aot");
const outfile = join(PACKAGE_DIRECTORY, isAheadOfTime ? "dist/tla-next-aot" : "dist/tla-next");

const result = await Bun.build({
  entrypoints: ["src/cli.ts", "src/prover/prove-worker.ts"].map((entry) =>
    join(PACKAGE_DIRECTORY, entry),
  ),
  compile: {
    outfile,
    // Bun 1.4.4 doesn't know aot yet; its canary does.
    ...(isAheadOfTime ? ({ aot: true } as object) : {}),
    assets: engine === undefined ? [] : [engine.to],
    autoloadDotenv: false,
    autoloadBunfig: false,
  },
  // The prover finds its workers and the engine beside itself, as dist does. The bytecode
  // executable embeds the entries and the addon side by side at its root, and the ahead-of-time
  // one the addon at its path from the package, so the entries go beside it.
  naming: isAheadOfTime ? `${EMBEDDED_DIRECTORY}/[name].[ext]` : "[name].[ext]",
  bytecode: !isAheadOfTime,
  define: {
    TLA_NEXT_BINARY: "true",
    // HACK: the bytecode executable bundles each entry into one module, whose URL every module it
    // holds shares, while the ahead-of-time one keeps a module for each source file, at its path
    // from the package in Bun's embedded file system, /$bunfs/root. Each module would look for the
    // workers and the addon beside its own source file, so they all take the URL of the CLI's
    // entry instead.
    ...(isAheadOfTime && {
      "import.meta.url": JSON.stringify(`file:///$bunfs/root/${EMBEDDED_DIRECTORY}/cli.js`),
    }),
  },
  target: "bun",
  format: "esm",
  throw: false,
});

result.logs.forEach((log) => console.error(log));
if (!result.success) process.exit(1);

const cacheDirectory = mkdtempSync(join(tmpdir(), "tla-next-binary-"));
const checks = [
  ...(builtAddon === undefined
    ? []
    : [
        {
          directory: "tests/fixtures/commit",
          args: ["-workers", "2", "Commit.cfg"],
          env: { TLA_NEXT_ENGINE: "0" },
        },
        {
          directory: "tests/fixtures/commit",
          args: ["Commit.cfg"],
          env: { TLA_NEXT_ENGINE_ADDON: undefined },
        },
      ]),
  {
    directory: "tests/fixtures/obligations",
    args: ["tlapm", "--threads", "2", "--cache-dir", cacheDirectory, "Proofs.tla"],
    env: {},
  },
];
const failures = checks.flatMap((check) => {
  const run = spawnSync(outfile, check.args, {
    cwd: join(REPO_ROOT, check.directory),
    env: { ...process.env, ...check.env },
    encoding: "utf8",
  });
  return run.status === 0 ? [] : [`${check.args.join(" ")} in ${check.directory}:\n${run.stderr}`];
});
rmSync(cacheDirectory, { recursive: true, force: true });
if (failures.length > 0) {
  console.error(`${outfile} failed:\n${failures.join("\n")}`);
  process.exit(1);
}
