export const ENGINE_LABEL = "rust";

export const getEngineEnvironment = () => ({
  ...process.env,
  TLA_NEXT_ENGINE: process.env.TLA_NEXT_ENGINE ?? "debug",
});
