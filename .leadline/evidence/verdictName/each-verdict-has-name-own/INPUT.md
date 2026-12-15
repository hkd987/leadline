# Input

## Function under test

`export function verdictName(verdict: Verdict): 'pass' | 'warn' | 'fail'` in
`packages/core/src/state.ts` of the Leadline repository, revision `482abda`
(file SHA-256 `b8d2c46a989848adaf96d78afc69beb7fa9120fb37968775d5dcb699cd6d400e`),
copied unchanged as `state.ts`. It calls nothing.

```ts
/** Verdicts, ordered by severity so the worst can be taken with max. */
export const PASS = 0 as const;
export const WARN = 1 as const;
export const FAIL = 2 as const;
export type Verdict = typeof PASS | typeof WARN | typeof FAIL;

export function verdictName(verdict: Verdict): 'pass' | 'warn' | 'fail' {
  return verdict === PASS ? 'pass' : verdict === WARN ? 'warn' : 'fail';
}
```

## The rule (Leadline, `features/core/states.feature`)

```gherkin
@proves:verdictName @pattern:total
Rule: Each verdict has a name of its own
  Assumes: each verdict is 0 (pass), 1 (warn) or 2 (fail)
```

Pattern `total`: the function is defined on every input its precondition admits, and its result
is one of the allowed ones.

## Informal specification, one sentence at a time

1. Rule: "Each verdict has a name of its own."
2. Assumes: each verdict is 0 (pass), 1 (warn) or 2 (fail).
3. Return type: the name is `'pass'`, `'warn'` or `'fail'`.

## Tests (the rule's scenario, `features/step_definitions/states.steps.ts`)

| verdicts | expected names |
|---|---|
| 0, 1, 2 | "pass", "warn", "fail" |

## Inputs and outputs

- Input: `verdict`, a `Verdict` (the integers 0, 1, 2).
- Output: the returned name.

## What the source leaves unspecified

- Which name belongs to which verdict, beyond the Assumes line pairing 0 with pass, 1 with warn
  and 2 with fail; the spec takes that pairing.
- Behaviour on values outside 0..2: the type excludes them; the code names them `'fail'`.
