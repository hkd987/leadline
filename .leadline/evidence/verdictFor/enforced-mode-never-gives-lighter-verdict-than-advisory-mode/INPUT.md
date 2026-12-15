# Input

## Function under test

`export function verdictFor(state: State, mode: Mode, signedOff: boolean): Verdict` in
`packages/core/src/state.ts` of the Leadline repository, revision `482abda`
(file SHA-256 `b8d2c46a989848adaf96d78afc69beb7fa9120fb37968775d5dcb699cd6d400e`),
copied unchanged as `state.ts`. It calls nothing.

```ts
export const STATES = ['proved', 'stale', 'missing', 'refuted', 'inconclusive', 'recheck-failed', 'orphaned', 'unresolved'] as const;
export type State = (typeof STATES)[number];
// packages/core/src/model.ts
export const MODES = ['advisory', 'enforced'] as const;
export type Mode = (typeof MODES)[number];

export const PASS = 0 as const;
export const WARN = 1 as const;
export const FAIL = 2 as const;

/** The verdict for one state under a mode (spec: States and what CI does). */
export function verdictFor(state: State, mode: Mode, signedOff: boolean): Verdict {
  switch (state) {
    case 'proved':
      return PASS;
    case 'refuted':
    case 'recheck-failed':
    case 'unresolved':
      return FAIL;
    case 'stale':
    case 'missing':
    case 'orphaned':
      return mode === 'advisory' ? WARN : FAIL;
    case 'inconclusive':
      return mode === 'advisory' || signedOff ? WARN : FAIL;
  }
}
```

## The rule (Leadline, `features/core/states.feature`)

```gherkin
@proves:verdictFor @pattern:monotonic
Rule: Enforced mode never gives a lighter verdict than advisory mode
  Assumes: the state is one of the eight Leadline states
```

Pattern `monotonic`: moving the input one way never moves the result the other way. Here the
input that moves is the mode, from advisory to enforced, and the result is the verdict, ordered
by severity (`PASS < WARN < FAIL`, the order `evaluatePolicy` takes the worst by).

## Informal specification, one sentence at a time

1. Rule: "Enforced mode never gives a lighter verdict than advisory mode": for the same state and
   the same `signedOff`, the enforced verdict is at least the advisory one.
2. Assumes: the state is one of the eight Leadline states.
3. Return type: the result is a verdict, 0, 1 or 2.

## Tests (the rule's scenario, `features/step_definitions/states.steps.ts`)

| state | advisory | enforced |
|---|---|---|
| `missing` | `warn` (1) | `fail` (2) |

## Inputs and outputs

- Inputs: `state` (one of `STATES`), `mode` (`'advisory'` or `'enforced'`), `signedOff`
  (a boolean).
- Output: the returned verdict.

## What the source leaves unspecified

- Behaviour on a string outside `STATES`: the type excludes it; the `switch` then matches no case
  and the function returns `undefined`.
- Whether the verdict for each state is the right one (that is `classifyEntry`'s and the spec's
  business); only the order between the two modes is claimed.
