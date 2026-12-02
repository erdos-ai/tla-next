import { spawn } from "node:child_process";
import { appendFileSync, existsSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";

import { checkAllSources, getAddonPath, getNativeAddon, loadWasmEngine } from "../engine/native";
import { EngineUnavailableError } from "../errors";
import { EXIT_STATUS } from "../exit-codes";
import { getMachine, readFileKey, reportErrors } from "./shared";

const NOT_NATIVE_EXIT_CODE = 1;

const isWritten = (path: string, bytes: Uint8Array, isAppended: boolean) => {
  try {
    if (isAppended) appendFileSync(path, bytes);
    else writeFileSync(path, bytes);
    return true;
  } catch {
    return false;
  }
};

const getSeededKeys = (args: string[]) => {
  const config = args.indexOf("-config");
  const files = [args.at(-1), config === -1 ? undefined : args[config + 1]].filter(
    (file): file is string => file !== undefined && !file.startsWith("-"),
  );
  return [
    ...files.flatMap((file) => [`bytes:${file}`, `realpath:${file}`, `stat:${file}`]),
    "cwd",
    "tmpdir",
    "platform",
    `realpath:${tmpdir()}`,
  ];
};

const spawnNativeBinary = (binary: string, args: string[]) =>
  new Promise<number>((resolve, reject) => {
    const child = spawn(binary, args, { stdio: "inherit" });
    const signals: NodeJS.Signals[] =
      process.platform === "win32" ? ["SIGINT", "SIGTERM"] : ["SIGINT", "SIGTERM", "SIGHUP"];
    const handlers = signals.map((signal) => {
      const handler = () => {
        child.kill(signal);
      };
      process.on(signal, handler);
      return [signal, handler] as const;
    });
    const cleanup = () => {
      for (const [signal, handler] of handlers) {
        process.off(signal, handler);
      }
    };
    child.once("error", (error) => {
      cleanup();
      reject(error);
    });
    child.once("exit", (code, signal) => {
      cleanup();
      if (signal) {
        process.kill(process.pid, signal);
        return;
      }
      resolve(code ?? NOT_NATIVE_EXIT_CODE);
    });
  });

const runNatively = async (args: string[]) => {
  await loadWasmEngine();
  const addon = getNativeAddon();
  if (typeof addon === "string") throw new EngineUnavailableError(addon);
  const result = checkAllSources(addon, args, getMachine(), readFileKey, getSeededKeys(args));
  if (
    result.kind === "declined" &&
    result.reason === "distributed checking requires the native binary"
  ) {
    const path = getAddonPath();
    const binary =
      path &&
      join(dirname(path), "bin", process.platform === "win32" ? "prove-it.exe" : "prove-it");
    if (binary && existsSync(binary)) {
      // Keep the worker's PID so a supervisor can stop it while a request is outstanding.
      if (process.platform !== "win32" && process.execve) {
        process.execve(binary, [binary, ...args], process.env);
      }
      return spawnNativeBinary(binary, args);
    }
  }
  const unwritten =
    result.kind === "checked"
      ? result.writes.find((write) => !isWritten(write.path, write.bytes, write.isAppended))
      : undefined;
  if (result.kind === "declined" || unwritten !== undefined) {
    console.error(
      `prove-it: not native yet: ${result.kind === "declined" ? result.reason : `a file it can't write: ${unwritten?.path}`}`,
    );
    return NOT_NATIVE_EXIT_CODE;
  }
  process.stdout.write(result.out);
  process.stderr.write(result.err);
  return result.exitCode;
};

const run = async (args: string[]) => {
  if (args[0] !== "tlapm") return runNatively(args);
  const tlapm = await import("./tlapm");
  return reportErrors(() => tlapm.runTlapm(args.slice(1)));
};

export const runCli = async () => {
  process.exitCode = await run(process.argv.slice(2)).catch((error: unknown) => {
    if (!(error instanceof EngineUnavailableError)) throw error;
    console.error(error.message);
    return EXIT_STATUS.error;
  });
};
