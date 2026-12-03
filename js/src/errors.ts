// The RangeError for a stack overflow, which TLC raises as a Java StackOverflowError. V8 and
// JavaScriptCore word it the same, but JavaScriptCore ends it with a period.
export const isStackOverflow = (error: unknown) =>
  error instanceof RangeError && /^Maximum call stack size exceeded\.?$/.test(error.message);

export class TlaError extends Error {
  constructor(message: string, cause?: unknown) {
    super(message, { cause });
    this.name = "TlaError";
  }
}

export interface SyntaxFailure {
  reason: string;
  line: number;
  column: number;
  isEnd: boolean;
}

export interface SanyError {
  location: string;
  message: string;
}

interface SanyReport {
  errors: SanyError[];
  warnings: SanyError[];
  isFatal: boolean;
  parseError?: string;
}

export class TlaSyntaxError extends TlaError {
  failure: SyntaxFailure | undefined;
  sany: SanyReport | undefined;

  constructor(message: string, cause?: unknown, failure?: SyntaxFailure, sany?: SanyReport) {
    super(message, cause);
    this.name = "TlaSyntaxError";
    this.failure = failure;
    this.sany = sany;
  }
}

export const createSanyError = (
  errors: SanyError[],
  isFatal = false,
  parseError?: string,
  warnings: SanyError[] = [],
) =>
  new TlaSyntaxError(
    errors.map((error) => `${error.location}\n\n${error.message}`).join("\n\n"),
    undefined,
    undefined,
    { errors, warnings, isFatal, parseError },
  );

export class TlaConfigError extends TlaError {
  constructor(message: string, cause?: unknown) {
    super(message, cause);
    this.name = "TlaConfigError";
  }
}

export class TlaEvaluationError extends TlaError {
  constructor(message: string, cause?: unknown) {
    super(message, cause);
    this.name = "TlaEvaluationError";
  }
}

export const STACK_OVERFLOW_MESSAGE =
  "This was a Java StackOverflowError. It was probably the result\nof an incorrect recursive function definition that caused TLC to enter\nan infinite loop when trying to compute the function or its application\nto an element in its putative domain.";

// A Java StackOverflowError, which TLC catches only at the top, unlike the exceptions of evaluation.
export class TlaStackOverflowError extends TlaEvaluationError {
  constructor() {
    super(STACK_OVERFLOW_MESSAGE);
  }
}

interface TlapmReport {
  failure?: string;
  exception?: string;
}

export class TlaProofError extends TlaError {
  failure: string | undefined;
  exception: string;

  constructor(message: string, report: TlapmReport = {}) {
    super(message);
    this.name = "TlaProofError";
    this.failure = report.exception === undefined ? (report.failure ?? message) : undefined;
    this.exception = report.exception ?? `Failure(${JSON.stringify(this.failure)})`;
  }
}

export class TlapmBugError extends TlaProofError {
  constructor(exception = "Assert_failure") {
    super("Oops, this seems to be a bug in TLAPM.", { exception });
    this.name = "TlaProofError";
  }
}

export class TlaProverError extends TlaError {
  constructor(message: string, cause?: unknown) {
    super(message, cause);
    this.name = "TlaProverError";
  }
}

export class TlaUnsupportedError extends TlaError {
  constructor(message: string, cause?: unknown) {
    super(message, cause);
    this.name = "TlaUnsupportedError";
  }
}

export class EngineInvariantError extends TlaError {
  constructor(message: string) {
    super(message);
    this.name = "EngineInvariantError";
  }
}

export class EngineUnavailableError extends Error {
  constructor(reason: string) {
    super(
      `The native engine is unavailable: ${reason}. Install @atemp/prove-it with its optional dependencies on a supported platform.`,
    );
    this.name = "EngineUnavailableError";
  }
}

export class WebAssemblyStackError extends Error {
  constructor() {
    super(
      "The WebAssembly engine ran out of stack: the spec recurses or nests deeper than the host's stack holds there, about 1,000 calls of a recursive operator. Check it with the native addon or the prove-it binary, which recurse to 20,000 calls.",
    );
    this.name = "WebAssemblyStackError";
  }
}

export class MissingBuildFileError extends TlaError {
  constructor(url: URL) {
    super(`Cannot find ${url.href}, which the build puts beside the bundle.`);
    this.name = "MissingBuildFileError";
  }
}
