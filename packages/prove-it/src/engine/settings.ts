const getEnvironment = () =>
  (globalThis as { process?: { env?: Record<string, string | undefined> } }).process?.env;

export const reportEngine = (message: string) => {
  if (getEnvironment()?.PROVE_IT_ENGINE === "debug") console.error(`[engine] ${message}`);
};

export const getEngineAddon = () => getEnvironment()?.PROVE_IT_ENGINE_ADDON;

export const getEngineWasm = () => getEnvironment()?.PROVE_IT_ENGINE_WASM;

export const getEnvironmentSetting = (name: string) => getEnvironment()?.[name];

export const getEngineVariables = () =>
  Object.entries(getEnvironment() ?? {}).filter(
    (entry): entry is [string, string] =>
      entry[0].startsWith("PROVE_IT_") && entry[1] !== undefined,
  );

const getMainThreadFileSystem = () => {
  const getBuiltinModule = (
    globalThis as { process?: { getBuiltinModule?: (name: string) => unknown } }
  ).process?.getBuiltinModule;
  const threads = getBuiltinModule?.("node:worker_threads") as
    { isMainThread: boolean } | undefined;
  return threads?.isMainThread
    ? (getBuiltinModule?.("node:fs") as
        | {
            appendFileSync: (path: string, text: string) => void;
          }
        | undefined)
    : undefined;
};

export const getCheckLog = () => {
  const path = getEnvironment()?.PROVE_IT_CHECK_LOG;
  const fileSystem = path ? getMainThreadFileSystem() : undefined;
  return path && fileSystem
    ? (entry: object) => fileSystem.appendFileSync(path, `${JSON.stringify(entry)}\n`)
    : undefined;
};
