import {
  accessSync,
  constants,
  existsSync,
  lstatSync,
  readdirSync,
  readFileSync,
  realpathSync,
  statSync,
} from "node:fs";
import { arch, availableParallelism, release, tmpdir, totalmem, type } from "node:os";
import { dirname, join } from "node:path";

import type { NativeMachine, SourceReaders } from "../engine/native.js";
import { getEngineVariables } from "../engine/settings.js";

const isFileWritable = (path: string) => {
  let target = path;
  if (existsSync(path)) {
    if (statSync(path).isDirectory()) return false;
  } else {
    target = dirname(path);
    if (!existsSync(target) || !statSync(target).isDirectory()) return false;
  }
  try {
    accessSync(target, constants.W_OK);
    return true;
  } catch {
    return false;
  }
};

export const fileReaders = {
  cwd: () => process.cwd(),
  tmpdir,
  platform: () => process.platform,
  variable: (name) => process.env[name],
  writable: (path) => (isFileWritable(path) ? "file" : undefined),
  "class-origin": (path) => {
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
  },
  stat: (path) =>
    existsSync(path) ? (statSync(path).isDirectory() ? "directory" : "file") : undefined,
  realpath: (path) => (existsSync(path) ? realpathSync.native(path) : undefined),
  bytes: (path) => {
    try {
      return statSync(path).isDirectory() ? undefined : new Uint8Array(readFileSync(path));
    } catch {
      return undefined;
    }
  },
  // The host reads alternating NUL-terminated mtimes and names.
  entries: (path) =>
    statSync(path, { throwIfNoEntry: false })?.isDirectory()
      ? readdirSync(path)
          .map((name) => `${statSync(join(path, name)).mtimeMs}\0${name}\0`)
          .join("")
      : undefined,
} satisfies SourceReaders;

// JavaScript takes an empty TZ for UTC and the JVM for unset, so the engine reads the system's zone
// for it. Bun gives undefined for the empty variable.
const getZoneRule = () => {
  if ("TZ" in process.env && !process.env.TZ) return "";
  const offset = -new Date().getTimezoneOffset();
  const hours = Math.floor(Math.abs(offset) / 60);
  const minutes = String(Math.abs(offset) % 60).padStart(2, "0");
  return `<${offset < 0 ? "-" : "+"}${String(hours).padStart(2, "0")}${minutes}>${offset > 0 ? "-" : ""}${hours}:${minutes}`;
};

export const getMachine = (): NativeMachine => [
  type(),
  release(),
  arch(),
  availableParallelism(),
  Math.floor(totalmem() / 1024 / 1024),
  process.pid,
  Date.now(),
  getZoneRule(),
  getEngineVariables(),
  false,
];
