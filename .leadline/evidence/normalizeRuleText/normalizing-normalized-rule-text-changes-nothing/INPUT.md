# Input

## Function under test

`export function normalizeRuleText(text: string): string` in `packages/core/src/text.ts` of
the Leadline repository, revision `df0166f` (file SHA-256
`9658163ce3ba39c4c2c55753af651300b00b271c8f7494048930fe2274e277ce`), copied unchanged as
`text.ts`. It calls `String.prototype.normalize`, `String.prototype.replace` and
`String.prototype.trim`.

```ts
const WHITESPACE = /\s+/gu;

/**
 * Canonical form of rule text: Unicode NFC, runs of whitespace collapsed to one
 * space, no leading or trailing space. Normalizing normalized text changes nothing.
 */
export function normalizeRuleText(text: string): string {
  return text.normalize('NFC').replace(WHITESPACE, ' ').trim();
}
```

## The rule (Leadline, `features/core/rule-text.feature`)

```gherkin
@proves:normalizeRuleText @pattern:idempotent
Rule: Normalizing normalized rule text changes nothing
  Assumes: the text is any Unicode string
  Assumes: String.prototype.normalize follows Unicode NFC, which leaves normalized text unchanged
```

Pattern `idempotent`: applying the function to its own result gives that result again.

## Informal specification, one sentence at a time

1. Doc comment: the canonical form is Unicode NFC, with runs of white space collapsed to one
   space and no leading or trailing space.
2. Doc comment and rule: normalizing normalized text changes nothing.
3. Assumes: the text is any Unicode string.
4. Assumes: `String.prototype.normalize` follows Unicode NFC, which leaves normalized text
   unchanged.

## Tests (the rule's scenario, `features/step_definitions/core.steps.ts`)

| text | first result | second result |
|---|---|---|
| `"  The fee   is never    negative  "` | `"The fee is never negative"` | `"The fee is never negative"` |

## Inputs and outputs

- Input: one string.
- Output: one string.

## What the source leaves unspecified

- What "white space" means: the `\s` class of ECMAScript regular expressions, which is also the
  set `trim()` removes (WhiteSpace and LineTerminator in ECMA-262).
- Which Unicode version NFC follows: the host's. The argument in `LEDGER.md` uses properties
  that Unicode's stability policy keeps fixed (canonical decompositions and combining classes
  of assigned characters).
