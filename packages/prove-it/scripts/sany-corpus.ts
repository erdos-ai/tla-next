import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  cpSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  realpathSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { basename, join, resolve } from "node:path";

import { CORPORA_DIRECTORY } from "./corpora";
import { getTranscript } from "./normalize-output";

const getOption = (name: string) => {
  const index = process.argv.indexOf(name);
  return index === -1 ? undefined : process.argv[index + 1];
};

const tlaplus = getOption("--tlaplus");
const specDirectory = getOption("--specs");
const classpath = getOption("--classpath");
const recordPath = getOption("--record");
const recordedPath = getOption("--recorded");
const isCliChecked = process.argv.includes("--cli");
if (
  (tlaplus !== undefined && specDirectory !== undefined) ||
  (classpath === undefined) === (recordedPath === undefined) ||
  (recordPath !== undefined && classpath === undefined) ||
  (isCliChecked && recordedPath === undefined)
) {
  console.error(
    'usage: bun scripts/sany-corpus.ts [--tlaplus <clone> | --specs <directory>] (--classpath <tla2tools> [--record <file>] | --recorded <file> [--cli]) [--native <binary>] [--main <class>] [--arguments "<argument> ..."] [--names <name>,...]',
  );
  process.exit(2);
}
const native = resolve(
  getOption("--native") ?? join(import.meta.dirname, "../native/target/release/prove-it"),
);
const cli = join(import.meta.dirname, "../dist/cli.js");
const main = getOption("--main") ?? "tlc2.TLC";
const ARGUMENTS = getOption("--arguments")?.split(" ") ?? [
  "-nowarning",
  "-noGenerateSpecTE",
  "-workers",
  "1",
  "-fp",
  "0",
  "-seed",
  "0",
];
const names = getOption("--names")?.split(",");

if (isCliChecked) {
  const probeDirectory = mkdtempSync(join(tmpdir(), "sany-corpus-engine-"));
  writeFileSync(join(probeDirectory, "M.tla"), "---- MODULE M ----\n====\n");
  const probe = spawnSync("node", [cli, "tla2sany.xml.XMLExporter", "M"], {
    cwd: probeDirectory,
    encoding: "utf8",
  });
  rmSync(probeDirectory, { recursive: true, force: true });
  if (probe.status !== 0) {
    console.error(
      `--cli needs the CLI to load the native engine, as an install does; set PROVE_IT_ENGINE_ADDON to the addon:\n${probe.stderr}${probe.stdout}`,
    );
    process.exit(1);
  }
}

const run = (command: string, args: string[], directory: string) => {
  const result = spawnSync(command, args, { cwd: directory, encoding: "utf8" });
  const stdout = result.stdout.replace(
    /^(Parsing file )\S*\/tla2sany\/StandardModules\//gm,
    "$1/tmp/tlc-0/",
  );
  const stderr = result.stderr
    .replace(/^Picked up JAVA_TOOL_OPTIONS:.*\n/gm, "")
    .replaceAll(realpathSync(directory), ".")
    .replaceAll(directory, ".");
  const xml = stdout.startsWith("<?xml")
    ? `XML of SHA-256 ${createHash("sha256").update(stdout).digest("hex")}, ${Buffer.byteLength(stdout)} bytes\n`
    : stdout;
  return getTranscript(String(result.status), xml, stderr);
};

const semantic = join(
  tlaplus ?? join(CORPORA_DIRECTORY, "sany"),
  "tlatools/org.lamport.tlatools/test/tla2sany/semantic",
);
const corpora =
  specDirectory === undefined
    ? ["error_corpus", "corpus"].map((corpus) => join(semantic, corpus))
    : [resolve(specDirectory)];
const recorded: Record<string, string> =
  recordedPath === undefined ? {} : JSON.parse(readFileSync(recordedPath, "utf8"));
const recording: Record<string, string> = {};
const counts = { same: 0, declined: 0, differs: 0 };
const count = (id: string, expected: string, actual: string) => {
  const outcome = actual.includes("prove-it: not native yet: ")
    ? "declined"
    : actual === expected
      ? "same"
      : "differs";
  counts[outcome] += 1;
  if (outcome !== "same") console.log(`${outcome} ${id}`);
};
for (const source of corpora) {
  const corpus = basename(source);
  const specs =
    names ??
    readdirSync(source)
      .filter((file) => file.endsWith(".tla"))
      .map((file) => file.slice(0, -".tla".length));
  for (const name of specs.toSorted()) {
    const id = `${corpus}/${name}`;
    const directory = mkdtempSync(join(tmpdir(), "sany-corpus-"));
    cpSync(source, directory, { recursive: true });
    writeFileSync(join(directory, `${name}.cfg`), "");
    const expected =
      classpath === undefined
        ? recorded[id]
        : run("java", ["-cp", classpath, main, ...ARGUMENTS, name], directory);
    if (expected === undefined) throw new Error(`${recordedPath} records nothing for ${id}`);
    if (recordPath !== undefined) recording[id] = expected;
    else {
      count(id, expected, run(native, [main, ...ARGUMENTS, name], directory));
      if (isCliChecked) {
        count(`${id} (cli)`, expected, run("node", [cli, main, ...ARGUMENTS, name], directory));
      }
    }
    rmSync(directory, { recursive: true, force: true });
  }
}
if (recordPath !== undefined) {
  writeFileSync(recordPath, `${JSON.stringify(recording, null, 2)}\n`);
  console.log(`recorded ${Object.keys(recording).length} specs in ${recordPath}`);
  process.exit(0);
}
console.log(
  `${counts.same} print what TLC prints, ${counts.declined} decline, ${counts.differs} differ`,
);
process.exit(counts.differs === 0 ? 0 : 1);
