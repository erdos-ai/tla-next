import {
  getNativeAddon,
  type NativeDecideRequest,
  type NativeObligationError,
} from "../src/engine/native";
import {
  EngineUnavailableError,
  TlapmBugError,
  TlaProofError,
  TlaProverError,
  TlaSyntaxError,
  TlaUnsupportedError,
} from "../src/errors";

interface LoadedModule {
  file: string;
  source: string;
}

type ModuleLoader = (name: string) => LoadedModule | undefined;

interface Needed {
  kind: "needed";
  keys: string[];
}

const BUG_MESSAGE = new TlapmBugError().message;

export const getObligationError = (error: NativeObligationError) => {
  if (error.name === "TlaProofError")
    return error.message === BUG_MESSAGE
      ? new TlapmBugError(error.exception)
      : new TlaProofError(
          error.message,
          error.failure === undefined ? { exception: error.exception } : { failure: error.failure },
        );
  if (error.name === "TlaSyntaxError") return new TlaSyntaxError(error.message);
  if (error.name === "TlaUnsupportedError") return new TlaUnsupportedError(error.message);
  return new TlaProverError(error.message);
};

const getAddon = () => {
  const addon = getNativeAddon();
  if (typeof addon === "string") throw new EngineUnavailableError(addon);
  return addon;
};

const readModules = <Result extends { kind: string }>(
  call: (known: [string, string | undefined][]) => Result | Needed | NativeObligationError,
  loadModule: ModuleLoader,
): Result => {
  const known = new Map<string, string | undefined>();
  for (;;) {
    const result = call([...known]);
    if ("keys" in result) {
      result.keys.forEach((key) => {
        const read = key.slice(key.indexOf(":") + 1);
        const loaded = loadModule(read.slice(0, read.lastIndexOf("#")));
        known.set(`module:${read}`, loaded?.source);
        known.set(`path:${read}`, loaded?.file);
      });
      continue;
    }
    if ("name" in result) throw getObligationError(result);
    return result;
  }
};

export const getObligations = (
  file: string,
  source: string,
  loadModule: ModuleLoader,
  encode: [number, string][] = [],
) => {
  const result = readModules(
    (known) => getAddon().obligations(file, source, known, encode),
    loadModule,
  );
  return {
    obligations: result.obligations,
    encodings: result.encodings.map((encoding) =>
      encoding.kind === "text" ? encoding.text : getObligationError(encoding),
    ),
  };
};

export const getObligationIndex = (obligations: { id: number }[], id: number) =>
  obligations.findLastIndex((obligation) => obligation.id === id);

export const encodeForBackend = (
  file: string,
  source: string,
  loadModule: ModuleLoader,
  id: number,
  prover: string,
) => {
  const index = getObligationIndex(getObligations(file, source, loadModule).obligations, id);
  const encoding = getObligations(file, source, loadModule, [[index, prover]]).encodings[0];
  if (encoding instanceof Error) throw encoding;
  return encoding;
};

export const getFingerprints = (file: string, source: string, loadModule: ModuleLoader) =>
  readModules((known) => getAddon().fingerprint(file, source, known), loadModule).fingerprints.map(
    (entry) => ({
      id: entry.id,
      fingerprint:
        typeof entry.fingerprint === "string"
          ? entry.fingerprint
          : getObligationError(entry.fingerprint),
    }),
  );

export const proveInRounds = (
  file: string,
  source: string,
  loadModule: (name: string) => string | undefined,
  answer: (request: NativeDecideRequest) => string,
) => {
  const known = new Map<string, string | undefined>();
  for (;;) {
    const result = getAddon().prove(file, source, [...known]);
    if (result.kind !== "needed") return result;
    result.keys.forEach((key) =>
      known.set(key, loadModule(key.slice("module:".length, key.lastIndexOf("#")))),
    );
    result.requests.forEach((request) => known.set(`decide:${request.key}`, answer(request)));
  }
};
