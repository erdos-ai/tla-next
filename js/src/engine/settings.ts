const getEnvironment = () => globalThis.process?.env;

export const reportEngine = (message: string) => {
  if (getEnvironment()?.TLA_NEXT_ENGINE === "debug") console.error(`[engine] ${message}`);
};

export const getEngineAddon = () => getEnvironment()?.TLA_NEXT_ENGINE_ADDON;

export const getEngineWasm = () => getEnvironment()?.TLA_NEXT_ENGINE_WASM;

export const getEngineVariables = () =>
  Object.entries(getEnvironment() ?? {}).filter(
    (entry): entry is [string, string] =>
      entry[0].startsWith("TLA_NEXT_") && entry[1] !== undefined,
  );

const getMainThreadFileSystem = () => {
  const getBuiltinModule = globalThis.process?.getBuiltinModule;
  return getBuiltinModule?.("node:worker_threads")?.isMainThread
    ? getBuiltinModule("node:fs")
    : undefined;
};

export const getCheckLog = () => {
  const path = getEnvironment()?.TLA_NEXT_CHECK_LOG;
  const fileSystem = path ? getMainThreadFileSystem() : undefined;
  return path && fileSystem
    ? (entry: object) => fileSystem.appendFileSync(path, `${JSON.stringify(entry)}\n`)
    : undefined;
};
