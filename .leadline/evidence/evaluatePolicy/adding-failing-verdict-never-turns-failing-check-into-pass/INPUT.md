# Input

## Function under test

`export function evaluatePolicy(verdicts: readonly Verdict[]): Verdict` in
`packages/core/src/state.ts` of the Leadline repository, revision `f2c304d`
(file SHA-256 `b8d2c46a989848adaf96d78afc69beb7fa9120fb37968775d5dcb699cd6d400e`),
copied unchanged as `state.ts`. It calls nothing.

```ts
/** Verdicts, ordered by severity so the worst can be taken with max. */
export const PASS = 0 as const;
export const WARN = 1 as const;
export const FAIL = 2 as const;
export type Verdict = typeof PASS | typeof WARN | typeof FAIL;

/** The worst verdict over all assessments. Adding a failing one never turns a failing check into a pass. */
export function evaluatePolicy(verdicts: readonly Verdict[]): Verdict {
  let worst: Verdict = PASS;
  for (const v of verdicts) {
    if (v > worst) {
      worst = v;
    }
  }
  return worst;
}
```

## The rule (Leadline, `features/core/states.feature`)

```gherkin
@proves:evaluatePolicy @pattern:monotonic
Rule: Adding a failing verdict never turns a failing check into a pass
  Assumes: each verdict is 0 (pass), 1 (warn) or 2 (fail)
```

Pattern `monotonic`: adding an input never improves the result.

## Informal specification, one sentence at a time

1. Type comment: "Verdicts, ordered by severity so the worst can be taken with max."
2. Doc comment: "The worst verdict over all assessments."
3. Doc comment and rule: "Adding a failing one never turns a failing check into a pass."
4. Assumes: each verdict is 0 (pass), 1 (warn) or 2 (fail).

## Tests (the rule's scenarios, `features/step_definitions/core.steps.ts`)

| verdicts | added | expected |
|---|---|---|
| pass, pass, fail | — | fail |
| warn, fail | pass | fail |

## Inputs and outputs

- Input: `verdicts`, an array of `Verdict` (the integers 0, 1, 2), possibly empty.
- Output: the returned `Verdict`.

## What the source leaves unspecified

- Whether "a failing verdict" in the rule means a `FAIL` (2) or any verdict; the rule is
  stated here for any added verdict, which covers both.
- Behaviour on values outside 0..2: the type excludes them; the code returns the largest
  value it sees, or 0.
