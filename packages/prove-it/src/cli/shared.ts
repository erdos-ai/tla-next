import {
  accessSync,
  constants,
  existsSync,
  globSync,
  lstatSync,
  readFileSync,
  realpathSync,
  statSync,
} from "node:fs";
import { arch, availableParallelism, release, tmpdir, totalmem, type } from "node:os";
import { dirname } from "node:path";

import type { NativeMachine } from "../engine/native";
import { getEngineVariables } from "../engine/settings";
import { getErrorExitCode, TlaError } from "../errors";

export const NOT_NATIVE_EXIT_CODE = 1;

const GLOB_CHARACTERS = /[*?[{]/;

interface InputPath {
  path: string;
  isGlobbed: boolean;
}

export const getInputPaths = (paths: string[]): InputPath[] =>
  paths.flatMap((arg): InputPath[] =>
    GLOB_CHARACTERS.test(arg)
      ? globSync(arg)
          .sort()
          .map((path) => ({ path, isGlobbed: true }))
      : [{ path: arg, isGlobbed: false }],
  );

const isWritable = (path: string) => {
  try {
    accessSync(path, constants.W_OK);
    return true;
  } catch {
    return false;
  }
};

const isFileWritable = (path: string) => {
  if (existsSync(path)) return !statSync(path).isDirectory() && isWritable(path);
  const directory = dirname(path);
  return existsSync(directory) && statSync(directory).isDirectory() && isWritable(directory);
};

export const readFileKey = (key: string) => {
  const [kind, ...rest] = key.split(":");
  const path = rest.join(":");
  if (kind === "class-origin") {
    try {
      lstatSync(path);
      return "present";
    } catch (error) {
      return typeof error === "object" &&
        error !== null &&
        "code" in error &&
        error.code === "ENOENT"
        ? "absent"
        : "unknown";
    }
  }
  if (kind === "variable") return process.env[path];
  if (kind === "platform") return process.platform;
  if (kind === "cwd") return process.cwd();
  if (kind === "tmpdir") return tmpdir();
  if (kind === "writable") return isFileWritable(path) ? "file" : undefined;
  if (!existsSync(path)) return undefined;
  const isDirectory = statSync(path).isDirectory();
  if (kind === "stat") return isDirectory ? "directory" : "file";
  if (kind === "realpath") return realpathSync.native(path);
  if (kind !== "bytes" || isDirectory) return undefined;
  try {
    return new Uint8Array(readFileSync(path));
  } catch {
    return undefined;
  }
};

export const reportErrors = async (run: () => number | Promise<number>) => {
  try {
    return await run();
  } catch (error) {
    if (!(error instanceof TlaError)) throw error;
    console.error(`${error.name}: ${error.message}`);
    return getErrorExitCode(error);
  }
};

const getZoneRule = () => {
  const offset = -new Date().getTimezoneOffset();
  const hours = Math.floor(Math.abs(offset) / 60);
  const minutes = String(Math.abs(offset) % 60).padStart(2, "0");
  return `<${offset < 0 ? "-" : "+"}${String(hours).padStart(2, "0")}${minutes}>${offset > 0 ? "-" : ""}${hours}:${minutes}`;
};

export const getMachine = (variables: [string, string][] = []): NativeMachine => [
  type(),
  release(),
  arch(),
  availableParallelism(),
  Math.floor(totalmem() / 1024 / 1024),
  process.pid,
  Date.now(),
  getZoneRule(),
  [...getEngineVariables(), ...variables],
  false,
];
