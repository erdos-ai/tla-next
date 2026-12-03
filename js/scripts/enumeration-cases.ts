export const CASE_STRINGS = ["a", "b", "c"];

export const encodeText = (text: string) =>
  Array.from(text, (character) => character.charCodeAt(0).toString(16).padStart(4, "0")).join("");

export const toRequests = (cases: string[]) => [
  `strings ${CASE_STRINGS.map((text) => `s${encodeText(text)}`).join(" ")}`,
  ...cases.flatMap((tokens, index) => [
    `value ${tokens}`,
    `enumerate q ${index}`,
    `enumerate s ${index}`,
  ]),
];

export const toCaseAnswers = (lines: string[]) =>
  lines.slice(1).filter((_, index) => index % 3 !== 0);
