// Keep the library, CLI, worker and their shared chunks side by side: the browser finds the
// engine and the proof worker relative to the chunk that requests them.

import { rmSync } from "node:fs";
import { join } from "node:path";

const PACKAGE_DIRECTORY = join(import.meta.dirname, "..");
const OUT_DIRECTORY = join(PACKAGE_DIRECTORY, "dist");

const LICENSE_BANNER = `/**
 * @license prove-it
 *
 * Copyright (c) Aiden Bai and Prove It contributors
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 */`;

rmSync(OUT_DIRECTORY, { recursive: true, force: true });

const result = await Bun.build({
  entrypoints: ["src/index.ts", "src/api.ts", "src/cli.ts", "src/prover/prove-worker.ts"].map(
    (entry) => join(PACKAGE_DIRECTORY, entry),
  ),
  outdir: OUT_DIRECTORY,
  naming: { entry: "[name].[ext]", chunk: "[name]-[hash].[ext]" },
  splitting: true,
  target: "node",
  format: "esm",
  banner: LICENSE_BANNER,
  throw: false,
});

result.logs.forEach((log) => console.error(log));
if (!result.success) process.exit(1);
