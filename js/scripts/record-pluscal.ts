import { spawnSync } from "node:child_process";
import {
  cpSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { delimiter, join, resolve } from "node:path";

const FIXTURES_DIRECTORY = join(import.meta.dir, "..", "..", "tests", "fixtures", "pluscal");

const jarPath = process.env.TLA2TOOLS_JAR;
if (!jarPath) {
  console.error("Set TLA2TOOLS_JAR to the path of tla2tools.jar");
  process.exit(1);
}
const classpath = jarPath
  .split(delimiter)
  .map((entry) => resolve(entry))
  .join(delimiter);

const TRANSLATOR_STATUSES = new Set([0, 255]);

// The JVM names the options its environment gives it, which differ between machines.
const dropJvmNotices = (text: string) =>
  text
    .split("\n")
    .filter((line) => !line.startsWith("Picked up "))
    .join("\n");

const record = (name: string) => {
  const directory = join(FIXTURES_DIRECTORY, name);
  const expected = join(directory, "expected");
  const argsPath = join(directory, "args");
  const args = existsSync(argsPath)
    ? readFileSync(argsPath, "utf8")
        .split("\n")
        .filter((line) => line !== "")
    : [];
  const work = mkdtempSync(join(tmpdir(), "pluscal-"));
  const input = readFileSync(join(directory, "input", `${name}.tla`), "utf8");
  cpSync(join(directory, "input", `${name}.tla`), join(work, `${name}.tla`));
  const run = spawnSync("java", ["-cp", classpath, "pcal.trans", ...args, name], {
    cwd: work,
    encoding: "utf8",
  });
  if (run.status === null || !TRANSLATOR_STATUSES.has(run.status)) {
    rmSync(work, { recursive: true });
    throw new Error(`java failed on ${name} with status ${run.status}:\n${run.stderr}`);
  }
  rmSync(expected, { recursive: true, force: true });
  mkdirSync(expected);
  writeFileSync(join(expected, "stdout"), run.stdout);
  const stderr = dropJvmNotices(run.stderr);
  if (stderr !== "") {
    writeFileSync(join(expected, "stderr"), stderr);
  }
  writeFileSync(join(expected, "status"), `${run.status}\n`);
  const translated = readFileSync(join(work, `${name}.tla`), "utf8");
  if (translated !== input) {
    writeFileSync(join(expected, `${name}.tla`), translated);
  }
  for (const written of [`${name}.cfg`, "AST.tla"]) {
    if (existsSync(join(work, written))) {
      cpSync(join(work, written), join(expected, written));
    }
  }
  rmSync(work, { recursive: true });
};

const named = process.argv.slice(2);
const names =
  named.length > 0
    ? named
    : readdirSync(FIXTURES_DIRECTORY, { withFileTypes: true })
        .filter((entry) => entry.isDirectory())
        .map((entry) => entry.name)
        .sort();
for (const name of names) {
  record(name);
}
console.log(`Recorded ${names.length} PlusCal fixtures`);
