# Input

## Function under test

`export function parseAssumes(description: string): readonly string[]` in
`packages/core/src/text.ts` of the Leadline repository, revision `482abda` (file SHA-256
`7b71f4526888eefea24df2a4334067d010a1fac80985a23f3eec41f551319e23`), copied unchanged as
`text.ts`. It calls `String.prototype.split`, `trim`, `replace` and `normalize` (through
`normalizeRuleText`), `RegExp.prototype.test` and `Array.prototype.map` and `filter`.

```ts
const WHITESPACE = /\s+/gu;

export function normalizeRuleText(text: string): string {
  return text.normalize('NFC').replace(WHITESPACE, ' ').trim();
}

const ASSUMES = /^assumes:\s*/iu;

/** The `Assumes:` lines of a rule description, normalized and without the prefix. */
export function parseAssumes(description: string): readonly string[] {
  return description
    .split(/\r?\n/u)
    .map((line) => line.trim())
    .filter((line) => ASSUMES.test(line))
    .map((line) => normalizeRuleText(line.replace(ASSUMES, '')))
    .filter((line) => line.length > 0);
}
```

## The rule (Leadline, `features/core/rule-text.feature`)

```gherkin
@proves:parseAssumes @pattern:bounds
Rule: Each Assumes line comes out trimmed, single-spaced and not empty
  Assumes: the rule description is any string
```

Pattern `bounds`: every output lies in a stated set, here the strings that are not empty, have no
white space at either end, and have no white space inside but single spaces.

## Informal specification, one sentence at a time

1. Doc comment: the result is the `Assumes:` lines of a rule description, normalized and without
   the prefix.
2. Rule: each result is trimmed (no white space at either end).
3. Rule: each result is single-spaced (its only white space is U+0020, never two side by side).
4. Rule: no result is empty.
5. Assumes: the rule description is any string.

## Tests (the rule's scenario, `features/step_definitions/text.steps.ts`)

| description | result |
|---|---|
| `"Assumes:   capCents  is zero or greater\n  assumes: the balance is whole\nASSUMES:\nThe fee is monthly"` | `["capCents is zero or greater", "the balance is whole"]` |

## Inputs and outputs

- Input: one string.
- Output: an array of strings.

## What the source leaves unspecified

- What "white space" means: the `\s` class of ECMAScript regular expressions, which is also the
  set `trim()` removes (WhiteSpace and LineTerminator in ECMA-262).
- Which letters `/assumes:/iu` matches: ECMAScript's simple case folding; besides the capitals,
  `ſ` (U+017F) matches `s` (checked over every code point with Node).
- Which Unicode version NFC follows: the host's. The rule holds whatever `normalize('NFC')`
  returns, so the encoding does not model it.
