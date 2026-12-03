import { describe, expect, it } from "bun:test";
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";

import { check, parseConfig, parseModule, TlaConfigError, TlaSyntaxError } from "../../src";
import { expectDeclined } from "../native-check";

const FIXTURES = join(import.meta.dirname, "../../../tests/fixtures");

// Models whose configurations assign values of each kind, substitute, scope to a module and
// define a constant operator by its values.
const MODELS = [
  ["commit", "Commit"],
  ["instances", "Scoping"],
  ["modules", "Scoped"],
  ["operator-constants", "ConstantOperatorConfiguration"],
  ["queue", "Queue"],
  ["randomization", "RandomModelValue"],
  ["symmetry", "SymmetricMessages"],
  ["tlc-spec", "Rich"],
  ["view", "ViewSymmetry"],
] as const;

const checkModel = (
  directory: string,
  name: string,
  config: string | ReturnType<typeof parseConfig>,
) => {
  const prints: string[] = [];
  return check({
    source: readFileSync(join(FIXTURES, directory, `${name}.tla`), "utf8"),
    config,
    loadModule: (module) => {
      const path = join(FIXTURES, directory, `${module}.tla`);
      return existsSync(path) ? readFileSync(path, "utf8") : undefined;
    },
    onPrint: (text) => prints.push(text),
  }).then((result) => ({ result, prints }));
};

describe("check takes a ModelConfig as its configuration file", () => {
  it.each(MODELS)("checks %s/%s as with the file's text", async (directory, name) => {
    const text = readFileSync(join(FIXTURES, directory, `${name}.cfg`), "utf8");
    expect(await checkModel(directory, name, parseConfig(text))).toEqual(
      await checkModel(directory, name, text),
    );
  });

  it("returns nested configuration sets through the bindings", () => {
    const depth = 8192;
    const config = parseConfig(`CONSTANT S = ${"{".repeat(depth)}x${"}".repeat(depth)}`);
    let value = config.constants[0].value;
    let levels = 0;
    while (value.kind === "Set") {
      value = value.elements[0];
      levels++;
    }
    expect(levels).toBe(depth);
    expect(value).toEqual({ kind: "ModelValue", name: "x" });
  });

  it("exposes absent scalar fields and omits absent assignment fields", () => {
    const config = parseConfig("CONSTANT N = 1");
    expect(Object.hasOwn(config, "init")).toBe(true);
    expect(config.init).toBeUndefined();
    expect(Object.keys(config.constants[0])).toEqual(["name", "value"]);
  });

  it("preserves UTF-16 code units and columns across both parser bindings", () => {
    const value = "\uD800\uF000\u{F0000}\uDC00\uFFFD";
    expect(parseConfig(`CONSTANT X = "${value}"`).constants[0].value).toEqual({
      kind: "String",
      value,
    });
    const body = parseModule(`---- MODULE M ----\nS == "${value}"\n====`).definitions[0].body;
    expect(body).toMatchObject({
      kind: "String",
      value,
      location: { range: { end: { column: value.length + 7 } } },
    });
    expect(() => parseConfig("INIT \uD800")).toThrow(
      new TlaConfigError(
        'TLC found an error in the configuration file:\nLexical error at line 1, column 6.  Encountered: "\\ud800" (55296), after : ""',
      ),
    );
    expect(() => parseModule("---- MODULE M ----\nS == \uDC00\n====")).toThrow(
      new TlaSyntaxError('Unexpected character "\\udc00" at line 2, column 6'),
    );
  });

  it("reads nested sets and reports errors after them", () => {
    const depth = 12_000;
    const set = `${"{".repeat(depth)}1${"}".repeat(depth)}`;
    let value = parseConfig(`CONSTANT X = ${set}`).constants[0].value;
    let levels = 0;
    while (value.kind === "Set") {
      value = value.elements[0];
      levels++;
    }
    expect(levels).toBe(depth);
    expect(value).toEqual({ kind: "Number", value: 1 });
    for (const source of [`CONSTANT X = ${set} Y`, `CONSTANT F(${set}`, `CONSTANT X = {${set}`]) {
      expect(() => parseConfig(source)).toThrow(TlaConfigError);
    }
  });

  it("rejects a parsed object that no configuration file represents", async () => {
    const config = parseConfig("INIT Init NEXT Next");
    config.invariants = ["A B"];
    await expectDeclined(
      { source: "---- MODULE M ----\n====", config },
      "a ModelConfig no configuration file holds",
    );
  });

  it("declines strings/StringOrder as with the file's text", async () => {
    const text = readFileSync(join(FIXTURES, "strings/StringOrder.cfg"), "utf8");
    const getOptions = (config: string | ReturnType<typeof parseConfig>) => ({
      source: readFileSync(join(FIXTURES, "strings/StringOrder.tla"), "utf8"),
      config,
    });
    await expectDeclined(getOptions(text), "the engine stopped: an invariant violated");
    await expectDeclined(
      getOptions(parseConfig(text)),
      "the engine stopped: an invariant violated",
    );
  });
});

// The binary reads a Java launch's -D, as the library passes systemProperties: it checks a spec that
// doesn't read them natively, and declines TLCGet of one that is set.
describe("check takes systemProperties as a Java launch's -D", () => {
  const getOptions = (source: string, prints: string[] = []) => ({
    source,
    config: "INIT Init\nNEXT Next",
    systemProperties: new Map([["color", "blue"]]),
    onPrint: (text: string) => prints.push(text),
  });
  const getRun = (source: string) => {
    const prints: string[] = [];
    return check(getOptions(source, prints)).then((result) => ({ status: result.status, prints }));
  };

  it("declines a property TLCGet names", async () => {
    await expectDeclined(
      getOptions(
        '---- MODULE P ----\nEXTENDS TLC\nVARIABLE x\nInit == PrintT(TLCGet("-Dcolor")) /\\ x = 0\nNext == UNCHANGED x\n====',
      ),
      "TLCGet of the system property color, which the command line sets",
    );
  });

  it("checks a spec that reads none", async () => {
    expect(
      await getRun(
        "---- MODULE Q ----\nEXTENDS TLC\nVARIABLE x\nInit == PrintT(1) /\\ x = 0\nNext == UNCHANGED x\n====",
      ),
    ).toEqual({ status: "success", prints: ["1"] });
  });
});
