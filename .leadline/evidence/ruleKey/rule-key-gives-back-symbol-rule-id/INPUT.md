# Input

## Function under test

`export function ruleKey(rule: { readonly symbol: string; readonly ruleId: string }): string` in
`packages/core/src/gherkin.ts` of the Leadline repository, revision `482abda`
(file SHA-256 `312a09d106b95dc7118384a57c543e101062b0f866de4c2cc548f4b6f250338e`),
copied unchanged as `gherkin.ts`. It calls nothing.

```ts
/** The key that pairs a rule with its evidence: primary symbol and rule id. */
export function ruleKey(rule: { readonly symbol: string; readonly ruleId: string }): string {
  return `${rule.symbol}#${rule.ruleId}`;
}
```

## The rule (Leadline, `features/core/rules.feature`)

```gherkin
@proves:ruleKey @pattern:round-trip
Rule: A rule key gives back its symbol and rule id
  Assumes: the rule id holds no "#"
```

Pattern `round-trip`: what is put together can be taken apart again. Here the key is split at
its last `#`, which is how a reader of the key gets the two parts back (`key.slice(0, p)` and
`key.slice(p + 1)` with `p = key.lastIndexOf('#')`).

## Informal specification, one sentence at a time

1. Doc comment: "The key that pairs a rule with its evidence: primary symbol and rule id."
2. Rule: "A rule key gives back its symbol and rule id."
3. Assumes: the rule id holds no "#". The symbol may hold one (a symbol is a function or method
   name and nothing stops it), so the split is at the last `#`.

## Tests

| symbol | rule id | expected key | source |
|---|---|---|---|
| `Fees.lateFee(int)` | `late-fee-never-decreases` | `Fees.lateFee(int)#late-fee-never-decreases` | the rule's scenario (`features/step_definitions/rules.steps.ts`) |
| `f` | `r` | `f#r` | `packages/core/src/gherkin.test.ts` |

## Inputs and outputs

- Input: an object with `symbol` and `ruleId`, two strings of any length (UTF-16 code units).
- Output: the returned string.

## What the source leaves unspecified

- How the key is read back: Leadline only compares keys for equality. The rule makes the split
  at the last `#` the reading, so that equal keys mean equal pairs.
- Whether the parts can be empty: the types allow it; the encoding admits empty parts.
