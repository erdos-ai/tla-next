export const ENGINE_LABEL = "rust";

export const getEngineEnvironment = () => ({
  ...process.env,
  TLA_NEXT_ENGINE: process.env.TLA_NEXT_ENGINE ?? "debug",
});

export const getEngineLine = (stderr: string) =>
  [...stderr.matchAll(/^\[engine\] (.*)$/gm)]
    .map((match) => match[1])
    .find(
      (line) =>
        !line.endsWith(" runs as closures") &&
        !line.startsWith("level of ") &&
        !line.startsWith("native: "),
    );

export const getNativeTier = (stderr: string) => {
  const match =
    /^\[engine\] native: (complete|stopped|declined|unavailable): (.*?)(?: \([\d.]+ ms\))?$/m.exec(
      stderr,
    );
  return match ? { tier: match[1], reason: match[2] } : undefined;
};

export const classifyEngineLine = (engineLine: string | undefined) => {
  if (engineLine === undefined) return { engine: "not reached", reason: undefined };
  if (engineLine.startsWith("checked ")) return { engine: "completed", reason: undefined };
  const skipped = /^skipped: (.*)$/.exec(engineLine);
  if (skipped) return { engine: "skipped", reason: skipped[1] };
  const handedOver = /^handed over after (\d+) ms: (.*)$/.exec(engineLine);
  return {
    engine: "handed over",
    reason: handedOver?.[2] ?? engineLine,
    engineMilliseconds: handedOver ? Number(handedOver[1]) : undefined,
  };
};
