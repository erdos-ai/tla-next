// An installed CLI runs the platform package's native binary where it can, and checks with the
// addon where it can't. The binary here is a script that says it ran.

import { afterAll, beforeAll, describe, expect, it } from "bun:test";
import { spawnSync } from "node:child_process";
import {
  chmodSync,
  closeSync,
  copyFileSync,
  cpSync,
  mkdirSync,
  mkdtempSync,
  openSync,
  readFileSync,
  realpathSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { release, tmpdir } from "node:os";
import { dirname, join } from "node:path";

import { ADDON_FILE } from "../../src/engine/native";

const COMMIT = join(import.meta.dirname, "../../../tests/fixtures/commit");
const DIST = join(import.meta.dirname, "../../dist");
const ADDON = process.env.TLA_NEXT_ENGINE_ADDON;
const SPAWN_LIMIT_MS = 30_000;

const suffixes = process.platform === "linux" ? ["-gnu", "-musl"] : [""];
const install: { directory: string } = { directory: "" };
const getPackage = () =>
  join(
    install.directory,
    `node_modules/@erdos-ai/tla-next-${process.platform}-${process.arch}${suffixes.find((suffix) => ADDON?.includes(suffix)) ?? suffixes[0]}`,
  );
const getBinary = () => join(getPackage(), "bin/tla-next");

const writeBinary = () => {
  mkdirSync(dirname(getBinary()), { recursive: true });
  writeFileSync(getBinary(), '#!/bin/sh\necho "native $$ $MARK"\nprintf "<%s>" "$@"\nexit 7\n');
  chmodSync(getBinary(), 0o755);
};

const getCli = () => join(install.directory, "node_modules/tla-next/dist/cli.js");

const run = (runtime: string, args: string[], env: Record<string, string | undefined> = {}) =>
  spawnSync(runtime, [getCli(), ...args], {
    cwd: COMMIT,
    encoding: "utf8",
    env: { ...process.env, TLA_NEXT_ENGINE_ADDON: undefined, ...env },
  });

const expectAddon = (result: ReturnType<typeof run>) => {
  expect({ status: result.status, stderr: result.stderr }).toEqual({ status: 0, stderr: "" });
  expect(result.stdout).toContain("251 distinct states found");
};

describe.if(ADDON !== undefined && process.platform !== "win32").each(["node", "bun"])(
  "the installed CLI in %s",
  (runtime) => {
    beforeAll(() => {
      install.directory = realpathSync(mkdtempSync(join(tmpdir(), "tla-next-native-binary-")));
      cpSync(DIST, join(install.directory, "node_modules/tla-next/dist"), { recursive: true });
      writeFileSync(
        join(install.directory, "node_modules/tla-next/package.json"),
        '{ "type": "module" }',
      );
      mkdirSync(getPackage(), { recursive: true });
      writeFileSync(join(getPackage(), "package.json"), "{}");
      copyFileSync(ADDON ?? "", join(getPackage(), ADDON_FILE));
    });
    afterAll(() => rmSync(install.directory, { recursive: true, force: true }));

    it(
      "becomes the native binary, with its arguments, environment, PID and exit code",
      () => {
        writeBinary();
        const result = run(runtime, ["a b", "", "é"], { MARK: "x=y" });
        expect(result.stderr).toBe("");
        expect(result.stdout).toBe(`native ${result.pid} x=y\n<a b><><é>`);
        expect(result.status).toBe(7);
      },
      SPAWN_LIMIT_MS,
    );

    it(
      "leaves the binary the other descriptors it was given",
      () => {
        writeBinary();
        writeFileSync(getBinary(), "#!/bin/sh\necho given >&3\n");
        const path = join(install.directory, "given");
        const file = openSync(path, "w");
        const result = spawnSync(runtime, [getCli()], {
          encoding: "utf8",
          stdio: ["pipe", "pipe", "pipe", file],
          env: { ...process.env, TLA_NEXT_ENGINE_ADDON: undefined },
        });
        closeSync(file);
        expect(result.stderr).toBe("");
        expect(readFileSync(path, "utf8")).toBe("given\n");
      },
      SPAWN_LIMIT_MS,
    );

    it.if(process.platform === "linux")(
      "keeps the descriptors of its own event loop from the binary",
      () => {
        writeBinary();
        writeFileSync(getBinary(), "#!/bin/sh\nreadlink /proc/$$/fd/*\n");
        const targets = run(runtime, []).stdout.split("\n");
        expect(targets.length).toBeGreaterThan(3);
        expect(targets.filter((target) => target.startsWith("anon_inode:"))).toEqual([]);
      },
      SPAWN_LIMIT_MS,
    );

    it(
      "gives the binary a variable that is set but empty",
      () => {
        writeBinary();
        writeFileSync(getBinary(), '#!/bin/sh\nenv | grep "^TZ="\n');
        expect(run(runtime, [], { TZ: "" }).stdout).toBe("TZ=\n");
      },
      SPAWN_LIMIT_MS,
    );

    it(
      "tells the binary what the runtime knows of the machine",
      () => {
        writeBinary();
        writeFileSync(getBinary(), '#!/bin/sh\nprintf "%s" "$TLA_NEXT_MACHINE"\n');
        const result = run(runtime, [], { TZ: "Etc/GMT+3", TMPDIR: "/tmp/a b" });
        const [name, cores, memory, zone, temporary] = result.stdout.split("\n");
        expect([name, zone, temporary]).toEqual([release(), "<-0300>3:00", "/tmp/a b"]);
        expect([Number(cores), Number(memory)].every((count) => count > 0)).toBe(true);
        expect(run(runtime, [], { TZ: "" }).stdout.split("\n")[3]).toBe("");
      },
      SPAWN_LIMIT_MS,
    );

    it(
      "checks with the addon where the binary can't run",
      () => {
        writeBinary();
        chmodSync(getBinary(), 0o644);
        expectAddon(run(runtime, ["Commit.cfg"]));
        writeFileSync(getBinary(), "#!/missing/loader\n");
        chmodSync(getBinary(), 0o755);
        expectAddon(run(runtime, ["Commit.cfg"]));
        rmSync(getBinary());
        expectAddon(run(runtime, ["Commit.cfg"]));
      },
      SPAWN_LIMIT_MS,
    );

    it(
      "checks with the addon TLA_NEXT_ENGINE_ADDON names",
      () => {
        writeBinary();
        expectAddon(run(runtime, ["Commit.cfg"], { TLA_NEXT_ENGINE_ADDON: ADDON }));
      },
      SPAWN_LIMIT_MS,
    );
  },
);
