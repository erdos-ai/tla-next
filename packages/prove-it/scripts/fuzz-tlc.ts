// Differential fuzzing of the native prove-it binary against TLC, beyond the corpus: seeded
// random TLA+ modules, each a batch of constant expressions over the standard modules (Naturals,
// Integers, Sequences, FiniteSets, Bags, TLC), CHOOSE, recursion, functions, records, sets and
// strings that the module prints with PrintT in ASSUMEs, or a small state machine with an invariant
// and a temporal property. TLC and prove-it run each module with the command line the
// differential gives a corpus model, and their normalised outputs must be equal. A run prove-it
// declines as not native yet is counted, not failed.
//
// A batch that differs is split, expression by expression, to the first one whose module alone
// differs, and that module is written to --out with TLC's and prove-it's outputs beside it.
// Usage: TLA2TOOLS_JAR=... bun scripts/run.ts fuzz-tlc --native path [--seed 1] [--runs 200]
//        [--batch 12] [--kind expr|spec|both] [--concurrency 3] [--out dir]
//        bun scripts/run.ts fuzz-tlc --native path --replay dir   (re-runs saved cases)

import { spawn } from "node:child_process";
import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

import { getOption } from "./corpora";
import { normalizeOutput } from "./normalize-output";

const jar = process.env.TLA2TOOLS_JAR;
const nativePath = getOption("--native");
if (!jar || !nativePath) {
  console.error("Set TLA2TOOLS_JAR to tla2tools.jar and pass --native with the prove-it binary");
  process.exit(2);
}
const seed = Number(getOption("--seed") ?? 1);
const runs = Number(getOption("--runs") ?? 200);
const batchSize = Number(getOption("--batch") ?? 12);
const kind = getOption("--kind") ?? "both";
const concurrency = Number(getOption("--concurrency") ?? 3);
const outDirectory = resolve(getOption("--out") ?? "fuzz-out");
const replayDirectory = getOption("--replay");

// A small, seeded generator (mulberry32), so a seed names the same modules on every machine.
const makeRandom = (start: number) => {
  let state = start >>> 0;
  const next = () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = state;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
  const int = (low: number, high: number) => low + Math.floor(next() * (high - low + 1));
  const pick = <T>(items: readonly T[]): T => items[Math.floor(next() * items.length)]!;
  const chance = (p: number) => next() < p;
  return { next, int, pick, chance };
};
type Random = ReturnType<typeof makeRandom>;

// The types an expression is generated at.
type Type =
  | { k: "int" }
  | { k: "bool" }
  | { k: "str" }
  | { k: "set"; of: Type }
  | { k: "seq"; of: Type }
  | { k: "fun"; from: Type; to: Type }
  | { k: "rec"; fields: [string, Type][] };

const INT: Type = { k: "int" };
const BOOL: Type = { k: "bool" };
const STR: Type = { k: "str" };
const setOf = (of: Type): Type => ({ k: "set", of });
const seqOf = (of: Type): Type => ({ k: "seq", of });

const sameType = (a: Type, b: Type): boolean => JSON.stringify(a) === JSON.stringify(b);

interface Scope {
  names: [string, Type][];
  counter: { n: number };
}

const STRINGS = ['"a"', '"b"', '"c"', '"ab"', '""', '"hello"', '"x y"'];
const FIELDS = ["a", "b", "c", "f"];

class Generator {
  constructor(private readonly r: Random) {}

  randomType(depth = 0): Type {
    const r = this.r;
    const base = r.pick([INT, INT, BOOL, STR]);
    if (depth >= 2 || r.chance(0.45)) return base;
    switch (r.int(0, 3)) {
      case 0:
        return setOf(this.randomType(depth + 1));
      case 1:
        return seqOf(this.randomType(depth + 1));
      case 2:
        return { k: "fun", from: r.pick([INT, STR]), to: this.randomType(depth + 1) };
      default: {
        const fields = FIELDS.filter(() => r.chance(0.5)).slice(0, 3);
        if (fields.length === 0) fields.push("a");
        return { k: "rec", fields: fields.map((f) => [f, this.randomType(depth + 1)]) };
      }
    }
  }

  fresh(scope: Scope) {
    scope.counter.n += 1;
    return `v${scope.counter.n}`;
  }

  // A small finite set of the given element type, to bind a variable over.
  smallSet(t: Type, scope: Scope, depth: number): string {
    const r = this.r;
    if (t.k === "int" && r.chance(0.5)) {
      const lo = r.int(-2, 3);
      return `${lo}..${lo + r.int(-1, 4)}`;
    }
    if (t.k === "bool" && r.chance(0.5)) return "BOOLEAN";
    return this.expr(setOf(t), scope, Math.max(depth, 3));
  }

  literal(t: Type, scope: Scope, depth: number): string {
    const r = this.r;
    switch (t.k) {
      case "int":
        return String(r.int(-3, 7));
      case "bool":
        return r.pick(["TRUE", "FALSE"]);
      case "str":
        return r.pick(STRINGS);
      case "set": {
        const n = r.int(0, 3);
        const items = Array.from({ length: n }, () => this.expr(t.of, scope, depth + 2));
        return `{${items.join(", ")}}`;
      }
      case "seq": {
        const n = r.int(0, 3);
        const items = Array.from({ length: n }, () => this.expr(t.of, scope, depth + 2));
        return `<<${items.join(", ")}>>`;
      }
      case "fun": {
        const v = this.fresh(scope);
        const domain = this.smallSet(t.from, scope, depth + 2);
        const inner: Scope = { ...scope, names: [...scope.names, [v, t.from]] };
        return `[${v} \\in ${domain} |-> ${this.expr(t.to, inner, depth + 2)}]`;
      }
      case "rec":
        return `[${t.fields.map(([f, ft]) => `${f} |-> ${this.expr(ft, scope, depth + 2)}`).join(", ")}]`;
    }
  }

  expr(t: Type, scope: Scope, depth: number): string {
    const r = this.r;
    const vars = scope.names.filter(([, vt]) => sameType(vt, t));
    if (vars.length > 0 && r.chance(0.3)) return r.pick(vars)[0];
    if (depth >= 4 || r.chance(depth * 0.12)) return this.literal(t, scope, depth);
    const d = depth + 1;
    const options: (() => string)[] = [
      () => this.literal(t, scope, depth),
      () =>
        `IF ${this.expr(BOOL, scope, d)} THEN ${this.expr(t, scope, d)} ELSE ${this.expr(t, scope, d)}`,
      () => {
        const n = this.fresh(scope);
        const bt = this.randomType(2);
        const inner: Scope = { ...scope, names: [...scope.names, [n, bt]] };
        return `LET ${n} == ${this.expr(bt, scope, d)} IN ${this.expr(t, inner, d)}`;
      },
      () => {
        const v = this.fresh(scope);
        const inner: Scope = { ...scope, names: [...scope.names, [v, t]] };
        const set = this.expr(setOf(t), scope, d);
        const p = this.expr(BOOL, inner, d);
        if (this.risky()) return `(CHOOSE ${v} \\in ${set} : ${p})`;
        const n = this.fresh(scope);
        return `(LET ${n} == ${set} IN IF \\E ${v} \\in ${n} : ${p} THEN CHOOSE ${v} \\in ${n} : ${p} ELSE ${this.literal(t, scope, 3)})`;
      },
      () =>
        `(CASE ${this.expr(BOOL, scope, d)} -> ${this.expr(t, scope, d)} [] ${this.expr(BOOL, scope, d)} -> ${this.expr(t, scope, d)}${!this.risky() ? ` [] OTHER -> ${this.expr(t, scope, d)}` : ""})`,
      () => {
        const ft: Type = r.chance(0.3) ? seqOf(t) : { k: "fun", from: r.pick([INT, STR]), to: t };
        const f = this.expr(ft, scope, d);
        const k = this.expr(ft.k === "fun" ? ft.from : INT, scope, d);
        if (this.risky()) return `${this.paren(f)}[${k}]`;
        const [fn, kn] = [this.fresh(scope), this.fresh(scope)];
        return `(LET ${fn} == ${f} IN LET ${kn} == ${k} IN IF ${kn} \\in DOMAIN ${fn} THEN ${fn}[${kn}] ELSE ${this.literal(t, scope, 3)})`;
      },
      () => {
        const sq = this.expr(seqOf(t), scope, d);
        if (this.risky()) return `Head(${sq})`;
        const n = this.fresh(scope);
        return `(LET ${n} == ${sq} IN IF ${n} = <<>> THEN ${this.literal(t, scope, 3)} ELSE Head(${n}))`;
      },
    ];
    const typed = this.typedOptions(t, scope, d);
    const all = [...typed, ...typed, ...options];
    return this.paren(r.pick(all)());
  }

  // Whether to generate a form that may fail, as applying a function outside its domain, so
  // TLC's failures compare too; most forms are guarded, so a batch mostly runs to its end.
  risky() {
    return this.r.chance(0.06);
  }

  paren(s: string) {
    return /^-?\w+$|^"[^"]*"$/.test(s) && !s.startsWith("-") ? s : `(${s})`;
  }

  typedOptions(t: Type, scope: Scope, d: number): (() => string)[] {
    const r = this.r;
    const e = (tt: Type, sc = scope) => this.paren(this.expr(tt, sc, d));
    const bind = (bt: Type, body: (inner: Scope, v: string) => string) => {
      const v = this.fresh(scope);
      const inner: Scope = { ...scope, names: [...scope.names, [v, bt]] };
      return body(inner, v);
    };
    switch (t.k) {
      case "int":
        return [
          () => `${e(INT)} ${r.pick(["+", "-", "*"])} ${e(INT)}`,
          () =>
            this.risky()
              ? `${e(INT)} ${r.pick(["\\div", "%"])} ${e(INT)}`
              : r.chance(0.5)
                ? `${e(INT)} \\div (LET ${this.fresh(scope)} == 0 IN ${r.pick(["1", "2", "-3", "4"])})`
                : `${e(INT)} % ${r.int(1, 4)}`,
          () => `${e(INT)} \\div ${r.pick(["1", "2", "(-3)", "4", "(-1)"])}`,
          () => `${e(INT)} ^ ${r.int(this.risky() ? 0 : 1, 3)}`,
          () => `-${e(INT)}`,
          () => `Cardinality(${this.expr(setOf(this.randomType(1)), scope, d)})`,
          () => `Len(${this.expr(seqOf(this.randomType(1)), scope, d)})`,
          () => `Len(${e(STR)})`,
          () => `SumSet(${this.expr(setOf(INT), scope, d)})`,
          () => `Fact[${r.int(0, 6)}]`,
          () => `Max(${this.expr(setOf(INT), scope, d)} \\cup {${r.int(-2, 2)}})`,
          () => `BagCardinality(SetToBag(${this.expr(setOf(this.randomType(1)), scope, d)}))`,
          () => `CopiesIn(${this.expr(INT, scope, d)}, ${this.bag(scope, d)})`,
          () =>
            `Cardinality(DOMAIN ${e({ k: "fun", from: r.pick([INT, STR]), to: this.randomType(1) })})`,
          () => {
            const rt = this.recWith(t);
            return `${e(rt)}.${rt.k === "rec" ? rt.fields.find(([, ft]) => sameType(ft, t))![0] : "a"}`;
          },
        ];
      case "bool":
        return [
          () => `${e(BOOL)} ${r.pick(["/\\", "\\/", "=>", "<=>"])} ${e(BOOL)}`,
          () => `~${e(BOOL)}`,
          () => `${e(INT)} ${r.pick(["<", "<=", ">", ">=", "=", "#"])} ${e(INT)}`,
          () => {
            const ot = this.randomType(1);
            return `${e(ot)} ${r.pick(["=", "#"])} ${e(ot)}`;
          },
          () => {
            const ot = this.randomType(1);
            return `${e(ot)} ${r.pick(["\\in", "\\notin"])} ${e(setOf(ot))}`;
          },
          () => {
            const ot = this.randomType(1);
            return `${e(setOf(ot))} ${"\\subseteq"} ${e(setOf(ot))}`;
          },
          () => {
            const bt = this.randomType(1);
            const set = this.smallSet(bt, scope, d);
            return bind(
              bt,
              (inner, v) =>
                `(${r.pick(["\\A", "\\E"])} ${v} \\in ${set} : ${this.expr(BOOL, inner, d)})`,
            );
          },
          () => `${e(INT)} \\in ${r.pick(["Nat", "Int", `${r.int(-1, 2)}..${r.int(1, 5)}`])}`,
          () => `${e(STR)} \\in STRING`,
          () => {
            const st = seqOf(this.randomType(1));
            return `${e(st)} \\in Seq(${this.smallSet(st.k === "seq" ? st.of : INT, scope, d)})`;
          },
          () => `IsFiniteSet(${this.expr(setOf(this.randomType(1)), scope, d)})`,
          () => `IsABag(${this.bag(scope, d)})`,
          () => `${this.bag(scope, d)} \\sqsubseteq ${this.bag(scope, d)}`,
          () => `BagIn(${e(INT)}, ${this.bag(scope, d)})`,
          () => {
            const ft: Type = { k: "fun", from: INT, to: this.randomType(1) };
            return `${e(ft)} \\in [${this.smallSet(INT, scope, d)} -> ${this.smallSet(ft.to, scope, d)}]`;
          },
          () => {
            const rt = this.randomRec();
            return `${e(rt)} \\in [${rt.k === "rec" ? rt.fields.map(([f, ft]) => `${f} : ${this.smallSet(ft, scope, d)}`).join(", ") : ""}]`;
          },
          () => `IsPrime(${e(INT)})`,
        ];
      case "str":
        return [
          () => `${e(STR)} \\o ${e(STR)}`,
          () => `ToString(${e(this.randomType(1))})`,
          () => {
            const rt = this.recWith(t);
            return `${e(rt)}.${rt.k === "rec" ? rt.fields.find(([, ft]) => sameType(ft, t))![0] : "a"}`;
          },
        ];
      case "set": {
        const et = t.of;
        const opts: (() => string)[] = [
          () => `${e(t)} ${r.pick(["\\cup", "\\cap", "\\", "\\union", "\\intersect"])} ${e(t)}`,
          () => {
            const bt = this.randomType(1);
            const set = this.smallSet(bt, scope, d);
            return bind(bt, (inner, v) => `{${this.expr(et, inner, d)} : ${v} \\in ${set}}`);
          },
          () => {
            const set = this.smallSet(et, scope, d);
            return bind(et, (inner, v) => `{${v} \\in ${set} : ${this.expr(BOOL, inner, d)}}`);
          },
          () => `UNION ${e(setOf(t))}`,
          () => `DOMAIN ${e({ k: "fun", from: et, to: this.randomType(1) })}`,
          () => `{${this.expr(et, scope, d)}}`,
          () => `Range(${e(seqOf(et))})`,
        ];
        if (et.k === "int") {
          opts.push(() => `${e(INT)}..${e(INT)}`);
          opts.push(() => `DOMAIN ${e(seqOf(this.randomType(1)))}`);
          opts.push(() => `BagToSet(${this.bag(scope, d)})`);
        }
        if (et.k === "set") opts.push(() => `SUBSET ${e(et)}`);
        if (et.k === "seq") {
          opts.push(() => `Permutations(${this.smallSet(et.of, scope, d)})`);
        }
        if (et.k === "fun")
          opts.push(
            () => `[${this.smallSet(et.from, scope, d)} -> ${this.smallSet(et.to, scope, d)}]`,
          );
        if (et.k === "rec")
          opts.push(
            () =>
              `[${et.fields.map(([f, ft]) => `${f} : ${this.smallSet(ft, scope, d)}`).join(", ")}]`,
          );
        if (et.k === "bool") opts.push(() => "BOOLEAN");
        return opts;
      }
      case "seq": {
        const et = t.of;
        return [
          () => `Append(${e(t)}, ${this.expr(et, scope, d)})`,
          () => `${e(t)} \\o ${e(t)}`,
          () =>
            this.risky() ? `Tail(${e(t)})` : `Tail(${e(t)} \\o <<${this.expr(et, scope, d)}>>)`,
          () =>
            this.risky()
              ? `SubSeq(${e(t)}, ${e(INT)}, ${e(INT)})`
              : `SubSeq(${e(t)} \\o <<${this.expr(et, scope, d)}>>, 1, ${r.int(0, 1)})`,
          () =>
            bind(
              et,
              (inner, v) => `SelectSeq(${e(t)}, LAMBDA ${v} : ${this.expr(BOOL, inner, d)})`,
            ),
          () => `Reverse(${e(t)})`,
          () =>
            et.k === "int"
              ? `SortSeq(${e(t)}, LAMBDA p, q : p ${r.pick(["<", ">"])} q)`
              : `[${this.fresh(scope)} \\in 1..${r.int(0, 3)} |-> ${this.expr(et, scope, d)}]`,
          () =>
            bind(INT, (inner, v) => `[${v} \\in 1..${r.int(0, 3)} |-> ${this.expr(et, inner, d)}]`),
          () => `${e(t)} \\o <<${this.expr(et, scope, d)}>>`,
          () => `[${e(t)} EXCEPT ![${e(INT)}] = ${this.expr(et, scope, d)}]`,
        ];
      }
      case "fun": {
        return [
          () => `[${e(t)} EXCEPT ![${this.expr(t.from, scope, d)}] = ${this.expr(t.to, scope, d)}]`,
          () => `[${e(t)} EXCEPT ![${this.expr(t.from, scope, d)}] = @]`,
          () => `(${this.expr(t.from, scope, d)} :> ${this.expr(t.to, scope, d)}) @@ ${e(t)}`,
          () => `${e(t)} @@ ${e(t)}`,
          () =>
            bind(
              t.from,
              (inner, v) =>
                `[${v} \\in ${this.smallSet(t.from, scope, d)} |-> ${this.expr(t.to, inner, d)}]`,
            ),
          () => (t.from.k === "int" ? e(seqOf(t.to)) : this.literal(t, scope, d)),
        ];
      }
      case "rec":
        return [
          () => {
            const [f, ft] = r.pick(t.fields);
            return `[${e(t)} EXCEPT !.${f} = ${this.expr(ft, scope, d)}]`;
          },
          () => this.literal(t, scope, d),
        ];
    }
  }

  bag(scope: Scope, d: number): string {
    const r = this.r;
    if (d >= 4) return `SetToBag(${this.literal(setOf(INT), scope, 4)})`;
    return r.pick([
      () => `SetToBag(${this.expr(setOf(INT), scope, d)})`,
      () => `(${this.bag(scope, d + 1)} (+) ${this.bag(scope, d + 1)})`,
      () => `(${this.bag(scope, d + 1)} (-) ${this.bag(scope, d + 1)})`,
      () => `[${this.fresh(scope)} \\in ${this.smallSet(INT, scope, d)} |-> ${r.int(1, 3)}]`,
    ])();
  }

  randomRec(): Type {
    const r = this.r;
    const fields = FIELDS.filter(() => r.chance(0.5));
    if (fields.length === 0) fields.push("b");
    return { k: "rec", fields: fields.map((f) => [f, this.randomType(2)]) };
  }

  recWith(t: Type): Type {
    const rec = this.randomRec();
    if (rec.k === "rec") rec.fields[0] = [rec.fields[0]![0], t];
    return rec;
  }
}

const PRELUDE = `EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC

RECURSIVE SumSet(_)
SumSet(S) == IF S = {} THEN 0 ELSE LET y == CHOOSE y \\in S : TRUE IN y + SumSet(S \\ {y})

Fact[n \\in 0..6] == IF n = 0 THEN 1 ELSE n * Fact[n - 1]

Max(S) == CHOOSE m \\in S : \\A o \\in S : o <= m

Range(f) == {f[i] : i \\in DOMAIN f}

RECURSIVE Reverse(_)
Reverse(s) == IF s = <<>> THEN <<>> ELSE Append(Reverse(Tail(s)), Head(s))

IsPrime(n) == n > 1 /\\ \\A d \\in 2..(n - 1) : n % d # 0
`;

const exprModule = (name: string, expressions: string[]) => `---- MODULE ${name} ----
${PRELUDE}
${expressions.map((e, i) => `ASSUME PrintT(<<${i + 1}, ${e}>>)`).join("\n")}

VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
`;

const EXPR_CONFIG = "INIT Init\nNEXT Next\n";

// A small state machine: counters over a bounded range, with random guards, an invariant and a
// temporal property, under weak or strong fairness, so liveness checking and its counterexamples
// compare too.
const specModule = (r: Random, name: string) => {
  const g = new Generator(r);
  const scope: Scope = {
    names: [
      ["x", INT],
      ["y", INT],
    ],
    counter: { n: 0 },
  };
  const bound = r.int(2, 4);
  const guard = () => g.expr(BOOL, scope, 3);
  const actions = Array.from({ length: r.int(1, 3) }, (_, i) => {
    const v = r.pick(["x", "y"]);
    const other = v === "x" ? "y" : "x";
    const rhs = r.pick([
      `(${v} + 1) % ${bound}`,
      `(${v} + ${other}) % ${bound}`,
      `${bound - 1} - ${v}`,
      `${r.int(0, bound - 1)}`,
    ]);
    const ch = r.chance(0.3) ? `${v}' \\in {${rhs}, ${r.int(0, bound - 1)}}` : `${v}' = ${rhs}`;
    return `A${i} == /\\ ${guard()}\n      /\\ ${ch}\n      /\\ UNCHANGED ${other}`;
  });
  const fairness = actions
    .map((_, i) => (r.chance(0.5) ? `/\\ ${r.pick(["WF", "SF"])}_vars(A${i})` : ""))
    .filter(Boolean)
    .join(" ");
  const pred = () => g.expr(BOOL, scope, 3);
  const property = r.pick([
    () => `[]<>(${pred()})`,
    () => `<>[](${pred()})`,
    () => `(${pred()}) ~> (${pred()})`,
    () => `<>(${pred()})`,
    () => `[](${pred()} => <>(${pred()}))`,
    () => `[][x' >= x \\/ y' # y]_vars`,
  ])();
  const text = `---- MODULE ${name} ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC

VARIABLES x, y
vars == <<x, y>>

Init == x \\in 0..${r.int(0, bound - 1)} /\\ y = ${r.int(0, bound - 1)}
${actions.join("\n")}
Next == ${actions.map((_, i) => `A${i}`).join(" \\/ ")}${r.chance(0.3) ? " \\/ UNCHANGED vars" : ""}
Spec == Init /\\ [][Next]_vars ${fairness}

Inv == ${pred()}
Prop == ${property}
====
`;
  const config = `SPECIFICATION Spec\n${r.chance(0.5) ? "INVARIANT Inv\n" : ""}PROPERTY Prop\n${r.chance(0.3) ? "CHECK_DEADLOCK FALSE\n" : ""}`;
  return { text, config };
};

const javaEnvironment = Object.fromEntries(
  Object.entries(process.env).filter(
    ([n]) => !["JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS"].includes(n),
  ),
);

const run = (command: string, args: string[], cwd: string, env: NodeJS.ProcessEnv) =>
  new Promise<string>((done) => {
    const child = spawn(command, args, { cwd, env });
    const chunks: Buffer[] = [];
    child.stdout.on("data", (c: Buffer) => chunks.push(c));
    child.stderr.on("data", (c: Buffer) => chunks.push(c));
    child.on("close", (code, signal) =>
      done(`exit ${code ?? signal}\n${normalizeOutput(Buffer.concat(chunks).toString("utf8"))}`),
    );
  });

const tlcArguments = (metadir: string, name: string) => [
  "-workers",
  "1",
  "-nowarning",
  "-seed",
  "0",
  "-fp",
  "0",
  "-lncheck",
  "final",
  "-noGenerateSpecTE",
  "-metadir",
  metadir,
  "-config",
  `${name}.cfg`,
  `${name}.tla`,
];

interface Comparison {
  tlc: string;
  native: string;
  declined: boolean;
}

const compare = async (name: string, text: string, config: string): Promise<Comparison> => {
  const directory = mkdtempSync(join(tmpdir(), "fuzz-tlc-"));
  writeFileSync(join(directory, `${name}.tla`), text);
  writeFileSync(join(directory, `${name}.cfg`), config);
  const [tlc, native] = await Promise.all([
    run(
      "java",
      [
        "-XX:+UseParallelGC",
        "-Xmx512m",
        "-Xss4m",
        "-cp",
        jar,
        "tlc2.TLC",
        ...tlcArguments(join(directory, "tlc-meta"), name),
      ],
      directory,
      javaEnvironment,
    ),
    run(nativePath, tlcArguments(join(directory, "native-meta"), name), directory, process.env),
  ]);
  rmSync(directory, { recursive: true, force: true });
  return { tlc, native, declined: native.includes("prove-it: not native yet") };
};

const saveCase = (name: string, text: string, config: string, result: Comparison) => {
  const directory = join(outDirectory, name);
  mkdirSync(directory, { recursive: true });
  writeFileSync(join(directory, `${name}.tla`), text);
  writeFileSync(join(directory, `${name}.cfg`), config);
  writeFileSync(join(directory, "tlc.out"), result.tlc);
  writeFileSync(join(directory, "prove-it.out"), result.native);
};

const firstDifference = (a: string, b: string) => {
  const al = a.split("\n");
  const bl = b.split("\n");
  for (let i = 0; i < Math.max(al.length, bl.length); i++)
    if (al[i] !== bl[i]) return `  tlc:      ${al[i] ?? "<end>"}\n  prove-it: ${bl[i] ?? "<end>"}`;
  return "";
};

const tally = { runs: 0, same: 0, declined: 0, differ: 0, tlcFailed: 0 };

const runOne = async (index: number) => {
  const r = makeRandom(seed * 1000003 + index);
  const isSpec = kind === "spec" || (kind === "both" && index % 3 === 2);
  if (isSpec) {
    const name = `FuzzSpec_${seed}_${index}`;
    const { text, config } = specModule(r, name);
    const result = await compare(name, text, config);
    tally.runs++;
    if (result.declined) tally.declined++;
    else if (result.tlc === result.native) tally.same++;
    else {
      tally.differ++;
      saveCase(name, text, config, result);
      console.log(`DIFF ${name}\n${firstDifference(result.tlc, result.native)}`);
    }
    return;
  }
  const g = new Generator(r);
  const expressions = Array.from({ length: batchSize }, () => {
    const scope: Scope = { names: [], counter: { n: 0 } };
    return g.expr(g.randomType(), scope, 0);
  });
  const name = `FuzzExpr_${seed}_${index}`;
  const result = await compare(name, exprModule(name, expressions), EXPR_CONFIG);
  tally.runs++;
  if (!result.tlc.startsWith("exit 0\n")) {
    tally.tlcFailed++;
    if (process.env.FUZZ_SHOW_FAILURES) {
      const lines = result.tlc.split("\n");
      const at = Math.max(
        0,
        lines.findIndex((l) => l.startsWith("Error:") || l.includes("Assumption")) - 8,
      );
      console.log(
        `TLC FAILED ${name}: ${lines
          .slice(at, at + 4)
          .join(" | ")
          .slice(0, 400)}`,
      );
      saveCase(`failed-${name}`, exprModule(name, expressions), EXPR_CONFIG, result);
    }
  }
  if (result.declined) {
    tally.declined++;
    // A decline hides everything after it; the expressions alone still compare.
  } else if (result.tlc === result.native) {
    tally.same++;
    return;
  } else tally.differ++;
  // Split to the expressions whose module alone differs.
  let isReproduced = false;
  for (const [i, e] of expressions.entries()) {
    const single = `${name}_${i + 1}`;
    const text = exprModule(single, [e]);
    const alone = await compare(single, text, EXPR_CONFIG);
    if (alone.declined) {
      const reason = /prove-it: not native yet: (.*)/.exec(alone.native)?.[1];
      if (result.declined) console.log(`DECLINE ${single}: ${reason}`);
      continue;
    }
    if (alone.tlc !== alone.native) {
      isReproduced = true;
      saveCase(single, text, EXPR_CONFIG, alone);
      console.log(`DIFF ${single}: ${e}\n${firstDifference(alone.tlc, alone.native)}`);
    }
  }
  // The expressions differ only together, as where one changes what TLC has interned.
  if (!result.declined && !isReproduced) {
    saveCase(name, exprModule(name, expressions), EXPR_CONFIG, result);
    console.log(`DIFF ${name} (the batch only)\n${firstDifference(result.tlc, result.native)}`);
  }
};

const replay = async (directory: string) => {
  let failures = 0;
  for (const name of readdirSync(directory).sort()) {
    const spec = join(directory, name, `${name}.tla`);
    if (!existsSync(spec)) continue;
    const result = await compare(
      name,
      readFileSync(spec, "utf8"),
      readFileSync(join(directory, name, `${name}.cfg`), "utf8"),
    );
    const status = result.declined ? "declined" : result.tlc === result.native ? "same" : "DIFFERS";
    if (status === "DIFFERS") failures++;
    console.log(
      `${status} ${name}${status === "DIFFERS" ? `\n${firstDifference(result.tlc, result.native)}` : ""}`,
    );
  }
  process.exit(failures > 0 ? 1 : 0);
};

if (replayDirectory) await replay(resolve(replayDirectory));
else {
  let next = 0;
  await Promise.all(
    Array.from({ length: concurrency }, async () => {
      while (next < runs) {
        const index = next++;
        await runOne(index);
        if (tally.runs % 20 === 0) console.log(`progress ${JSON.stringify(tally)}`);
      }
    }),
  );
  console.log(`done ${JSON.stringify(tally)}`);
}
