import type { NativeAddon } from "../../engine/native.js";
import { TlaUnsupportedError } from "../../errors.js";

// Loaded at runtime so browser bundles leave them out. prove loads this module only in Node and Bun.
const childProcess = process.getBuiltinModule("node:child_process");
const { once } = process.getBuiltinModule("node:events");
const fs = process.getBuiltinModule("node:fs");
const os = process.getBuiltinModule("node:os");
const path = process.getBuiltinModule("node:path");

export type TlapmResult =
  | { status: "proved"; prover: string }
  | { status: "trivial" }
  | { status: "failed"; reason: string };

interface TlapmOptions {
  readToolbox: NativeAddon["readToolbox"];
  signal?: AbortSignal;
  onResult?: (id: number, result: TlapmResult) => void;
}

export const proveWithTlapm = async (
  name: string,
  modules: Map<string, string>,
  options: TlapmOptions,
) => {
  const tlapm = (process.env.PATH ?? "")
    .split(path.delimiter)
    .map((directory) => path.join(directory, "tlapm"))
    .find((file) => fs.existsSync(file));
  if (tlapm === undefined)
    throw new TlaUnsupportedError("The tlapm backend needs tlapm on your PATH.");
  options.signal?.throwIfAborted();
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), "tla-ts-"));
  try {
    modules.forEach((source, moduleName) =>
      fs.writeFileSync(path.join(directory, `${moduleName}.tla`), source),
    );
    const child = childProcess.spawn(
      tlapm,
      ["--toolbox", "0", "0", "--cache-dir", path.join(directory, ".tlacache"), `${name}.tla`],
      { cwd: directory, stdio: ["ignore", "ignore", "pipe"] },
    );
    const kill = () => child.kill();
    options.signal?.addEventListener("abort", kill);
    const closed = once(child, "close");
    try {
      const results = new Map<number, TlapmResult>();
      const readResults = async () => {
        let pending = "";
        for await (const chunk of child.stderr.setEncoding("utf8")) {
          const output = options.readToolbox(pending + chunk);
          pending = output.pending;
          for (const [id, result] of output.results) {
            results.set(id, result);
            options.onResult?.(id, result);
          }
        }
      };
      await Promise.all([closed, readResults()]);
      options.signal?.throwIfAborted();
      return results;
    } finally {
      options.signal?.removeEventListener("abort", kill);
      if (child.exitCode === null && child.signalCode === null) kill();
      await closed;
    }
  } finally {
    fs.rmSync(directory, { recursive: true, force: true });
  }
};
