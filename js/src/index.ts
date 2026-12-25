import { prepareBrowserParser } from "./engine/native.js";

export * from "./api.js";

// parseModule and parseConfig are synchronous as soon as the browser import resolves.
await prepareBrowserParser();
