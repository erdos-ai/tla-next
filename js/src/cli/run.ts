import { spawn } from "node:child_process";
import {
  appendFileSync,
  cpSync,
  existsSync,
  mkdirSync,
  renameSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";

import {
  checkAllSources,
  getAddonPath,
  type NativeAddon,
  type NativeFileOperation,
  withReadyEngine,
} from "../engine/native.js";
import { getEngineAddon } from "../engine/settings.js";
import { EngineUnavailableError } from "../errors.js";
import { fileReaders, getMachine } from "./shared.js";

const applyFileOperation = (operation: NativeFileOperation) => {
  switch (operation[0]) {
    case "mkdir":
      return void mkdirSync(operation[1], { recursive: true });
    case "write":
      return writeFileSync(operation[1], operation[2]);
    case "remove":
      return rmSync(operation[1], { recursive: true, force: true });
    case "rename":
      return renameSync(operation[1], operation[2]);
    case "copy":
      return cpSync(operation[1], operation[2], { preserveTimestamps: true });
  }
};

// The check compares a copy of a zone's file with those of UTC and GMT.
const getZoneKeys = () => [
  "variable:TZ",
  "realpath:/etc/localtime",
  ...(fileReaders.realpath("/etc/localtime") === "/etc/localtime"
    ? ["/etc/localtime", "/usr/share/zoneinfo/UTC", "/usr/share/zoneinfo/GMT"].map(
        (path) => `bytes:${path}`,
      )
    : []),
];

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
    ...getZoneKeys(),
    `realpath:${tmpdir()}`,
  ];
};

const decline = (reason: string) => {
  console.error(`tla-next: not native yet: ${reason}`);
  return 1;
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
      resolve(code ?? 1);
    });
  });

const getNativeBinary = () => {
  const path = getAddonPath();
  return (
    path && join(dirname(path), "bin", process.platform === "win32" ? "tla-next.exe" : "tla-next")
  );
};

// The binary prints as it checks and reads files without a round trip through JavaScript, and keeps
// the PID, so a supervisor can stop it. The addon has loaded by now, so the binary beside it is for
// this system.
const execNativeBinary = (addon: NativeAddon, args: string[]) => {
  const binary = addon.exec && getNativeBinary();
  if (!binary) return;
  // Node writes its compile cache as it exits, which this process doesn't.
  process.getBuiltinModule?.("node:module").flushCompileCache?.();
  const [, release, , cores, memoryMegabytes, , , zone] = getMachine();
  const environment = Object.entries({
    ...process.env,
    TLA_NEXT_MACHINE: [release, cores, memoryMegabytes, zone, tmpdir()].join("\n"),
    // Bun gives undefined for a variable that is set but empty.
  }).map(([name, value]) => `${name}=${value ?? ""}`);
  addon.exec?.(binary, args, environment);
};

const run = async (args: string[]) => {
  const seeded = args[0] === "tlapm" ? [] : getSeededKeys(args);
  const result = await withReadyEngine((addon) => {
    // The binary declines a -userFile it can't put back, such as a terminal or a pipe, which this
    // process writes only once the check is done.
    if (getEngineAddon() === undefined && !args.includes("-userFile"))
      execNativeBinary(addon, args);
    return checkAllSources(addon, args, getMachine(), fileReaders, seeded);
  });
  if (
    result.kind === "declined" &&
    result.reason === "distributed checking requires the native binary"
  ) {
    const binary = getNativeBinary();
    if (binary && existsSync(binary)) {
      // Keep the worker's PID so a supervisor can stop it while a request is outstanding.
      if (process.platform !== "win32" && process.execve) {
        process.execve(binary, [binary, ...args], process.env);
      }
      return spawnNativeBinary(binary, args);
    }
  }
  if (result.kind === "declined") return decline(result.reason);
  for (const { path, bytes, isAppended } of result.writes) {
    try {
      if (isAppended) appendFileSync(path, bytes);
      else writeFileSync(path, bytes);
    } catch {
      return decline(`a file it can't write: ${path}`);
    }
  }
  for (const [operation, failure] of result.files) {
    try {
      applyFileOperation(operation);
    } catch {
      return decline(failure);
    }
  }
  process.stdout.write(result.out);
  process.stderr.write(result.err);
  return result.exitCode;
};

export const runCli = async () => {
  process.exitCode = await run(process.argv.slice(2)).catch((error: unknown) => {
    if (!(error instanceof EngineUnavailableError)) throw error;
    console.error(error.message);
    return 255;
  });
};
