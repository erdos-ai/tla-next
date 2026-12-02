import { prepareBrowserParser } from "./engine/native";

export * from "./api";

// parseModule and parseConfig are synchronous as soon as the browser import resolves.
await prepareBrowserParser();
