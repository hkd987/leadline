# Input

## Function under test

`export function ruleHashInput(rule: Rule): string` in `packages/core/src/gherkin.ts` of the
Leadline repository, revision `482abda`
(file SHA-256 `312a09d106b95dc7118384a57c543e101062b0f866de4c2cc548f4b6f250338e`),
copied unchanged as `gherkin.ts`. It calls nothing of Leadline's; it uses `Array.prototype.map`
and `Array.prototype.join`.

```ts
/**
 * The text a rule hash is computed over: everything that changes the claim. A change
 * to any of it makes existing evidence stale.
 */
export function ruleHashInput(rule: Rule): string {
  return [
    `pattern: ${rule.pattern}`,
    `proves: ${[rule.symbol, ...rule.alsoProves].join(' ')}`,
    `rule: ${rule.text}`,
    ...rule.assumes.map((a) => `assumes: ${a}`),
  ].join('\n');
}
```

`Rule` (`packages/core/src/model.ts`): `symbol: string`, `alsoProves: readonly string[]`,
`ruleId: string`, `pattern: Pattern` (one of `bounds`, `conservation`, `round-trip`,
`idempotent`, `monotonic`, `total`), `text: string`, `assumes: readonly string[]`, `scenarios`,
`location`. The function reads `pattern`, `symbol`, `alsoProves`, `text` and `assumes`.

## The rule (Leadline, `features/core/rules.feature`)

```gherkin
@proves:ruleHashInput @pattern:round-trip
Rule: The hash input of a rule gives back its pattern, symbols, text and Assumes lines
  Assumes: each symbol is non-empty and holds no white space
  Assumes: the rule text and the Assumes lines hold no line break
```

Pattern `round-trip`: what is put together can be taken apart again. Here the hash input is read
back by splitting it at its line breaks, stripping each line's prefix, and splitting the symbols
at their spaces. If it reads back, two rules that differ in any of these fields have different
hash inputs, so a change to any of them makes the evidence stale.

## Informal specification, one sentence at a time

1. Doc comment: "The text a rule hash is computed over: everything that changes the claim."
2. Doc comment: "A change to any of it makes existing evidence stale."
3. Rule: "The hash input of a rule gives back its pattern, symbols, text and Assumes lines."
4. Assumes: each symbol is non-empty and holds no white space. Leadline reads symbols from
   `@proves:` tags, which end at white space.
5. Assumes: the rule text and the Assumes lines hold no line break. Leadline reads both from
   single lines of a feature file.

## Tests

| rule | expected hash input | source |
|---|---|---|
| pattern `bounds`, proving `calculateFee`, "Fee is never negative and never exceeds the cap", Assumes "balance is zero or greater" | `pattern: bounds\nproves: calculateFee\nrule: Fee is never negative and never exceeds the cap\nassumes: balance is zero or greater` | `packages/core/src/gherkin.test.ts` |
| "The fee is never negative" proving `calculateFee` with pattern `bounds`, then its text becomes "The fee is never below zero" | the hash input changes | the rule's scenario (`features/step_definitions/rules.steps.ts`) |

## Inputs and outputs

- Input: a `Rule`; of it, the pattern, the symbol, the list `alsoProves`, the text and the list
  `assumes`, all strings of UTF-16 code units of any length.
- Output: the returned string.

## What the source leaves unspecified

- How the hash input is read back: Leadline only hashes it. The rule makes the reading above the
  one that must give the fields back.
- Whether a symbol may be empty: the Assumes line excludes it, but the reading gives back an empty
  symbol too, so the encoding admits it.
- White space in symbols other than a space and a line break: the Assumes line excludes it; only
  those two break the reading, so the encoding admits the rest.
