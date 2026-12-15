# Input

## Function under test

`export function unquotedRuleLines(text: string, rule: { readonly text: string; readonly assumes:
readonly string[] }): readonly string[]` in `packages/core/src/text.ts` of the Leadline
repository, revision `482abda` (file SHA-256
`7b71f4526888eefea24df2a4334067d010a1fac80985a23f3eec41f551319e23`), copied unchanged as
`text.ts`. It calls `String.prototype.split`, `slice`, `normalize`, `replace` and `trim`
(through `normalizeRuleText`), `RegExp.prototype.exec`, `Array.prototype.flatMap`, `map` and
`filter`, and `Set`.

```ts
const WHITESPACE = /\s+/gu;

export function normalizeRuleText(text: string): string {
  return text.normalize('NFC').replace(WHITESPACE, ' ').trim();
}

const QUOTED_LINE = /^(?:[>*-]\s*)*(?:(rule)|assumes):\s*/iu;

/**
 * The rule's `Rule:` and `Assumes:` lines, as they read now, that `text` does not quote. A line is
 * quoted when some line of `text`, normalized and without a leading `>`, `-` or `*`, is the same
 * line with its `Rule:` or `Assumes:` prefix. A run whose INPUT.md misses one was made for other
 * wording, or never quoted the rule.
 */
export function unquotedRuleLines(text: string, rule: { readonly text: string; readonly assumes: readonly string[] }): readonly string[] {
  const quoted = new Set(
    text.split(/\r?\n/u).flatMap((raw) => {
      const line = normalizeRuleText(raw);
      const prefix = QUOTED_LINE.exec(line);
      return prefix === null ? [] : [`${prefix[1] === undefined ? 'Assumes' : 'Rule'}: ${line.slice(prefix[0].length)}`];
    }),
  );
  return [`Rule: ${rule.text}`, ...rule.assumes.map((a) => `Assumes: ${a}`)].filter((line) => !quoted.has(line));
}
```

## The rule (Leadline, `features/core/rule-text.feature`)

```gherkin
@proves:unquotedRuleLines @pattern:monotonic
Rule: Adding lines to a text never adds an unquoted rule line
  Assumes: the added lines follow a line break
  Assumes: the text, the rule text and the Assumes lines are any strings
  Assumes: String.prototype.normalize follows Unicode NFC, which leaves a carriage return ending a line in place
```

Pattern `monotonic`: a larger input never gives a larger result, here a longer text never leaves
more rule lines unquoted.

## Informal specification, one sentence at a time

1. Doc comment: the result is the rule's `Rule:` and `Assumes:` lines, as they read now, that
   `text` does not quote.
2. Doc comment: a line is quoted when some line of `text`, normalized and without a leading `>`,
   `-` or `*`, is the same line with its `Rule:` or `Assumes:` prefix.
3. Rule: for any `more`, every line of `unquotedRuleLines(text + '\n' + more, rule)` is a line of
   `unquotedRuleLines(text, rule)` (both are filters of the same candidate lines).
4. Assumes: the added lines follow a line break (`text + '\n' + more`, not `text + more`).
5. Assumes: the text, the rule text and the Assumes lines are any strings.
6. Assumes: `String.prototype.normalize` follows Unicode NFC, which leaves a carriage return
   ending a line in place: `x + '\r'` normalizes to the normalization of `x`, then `'\r'`.

## Tests (the rule's scenario, `features/step_definitions/text.steps.ts`)

| text | rule | result |
|---|---|---|
| `"Rule: The fee is never negative"` | `The fee is never negative`, assuming `the cap is set` | `["Assumes: the cap is set"]` |
| `"Rule: The fee is never negative\nAssumes: the cap is set"` | the same | `[]` |

## Inputs and outputs

- Input: the text, the added lines, and the rule (its text and its Assumes lines).
- Output: the two results, for the text and for the text with the lines added.

## What the source leaves unspecified

- Which letters `/rule|assumes/iu` matches, and what `\s` is: ECMAScript's (simple case folding;
  WhiteSpace and LineTerminator). The rule holds whatever each line's entry is, so the encoding
  does not model them.
- Which Unicode version NFC follows: the host's. The rule needs only that NFC leaves a carriage
  return at the end of a line in place (it is a starter that composes with nothing).
