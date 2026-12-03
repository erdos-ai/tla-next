import { appendFileSync, existsSync, readFileSync, writeFileSync } from "node:fs";

export const readJournal = <Entry>(path: string): Entry[] =>
  existsSync(path)
    ? readFileSync(path, "utf8")
        .split("\n")
        .slice(0, -1)
        .map((line): Entry => JSON.parse(line))
    : [];

export const repairJournal = (path: string) => {
  if (!existsSync(path)) return;
  const text = readFileSync(path, "utf8");
  const end = text.lastIndexOf("\n") + 1;
  if (end < text.length) writeFileSync(path, text.slice(0, end));
};

export const appendJournal = (path: string, entry: unknown) =>
  appendFileSync(path, `${JSON.stringify(entry)}\n`);
