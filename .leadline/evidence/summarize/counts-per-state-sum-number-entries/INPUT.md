# Input

## Function under test

`export function summarize(states: readonly State[]): Summary` in
`packages/core/src/state.ts` of the Leadline repository, revision `89b507b`
(file SHA-256 `b8d2c46a989848adaf96d78afc69beb7fa9120fb37968775d5dcb699cd6d400e`), copied unchanged as `state.ts`. It calls nothing.

```ts
export const STATES = ['proved', 'stale', 'missing', 'refuted', 'inconclusive', 'recheck-failed', 'orphaned', 'unresolved'] as const;
export type State = (typeof STATES)[number];

export type Summary = Readonly<Record<State, number>> & { readonly total: number };

/** Counts per state. The counts sum to the number of states given. */
export function summarize(states: readonly State[]): Summary {
  const counts: Record<State, number> = {
    proved: 0, stale: 0, missing: 0, refuted: 0, inconclusive: 0, 'recheck-failed': 0, orphaned: 0, unresolved: 0,
  };
  for (const s of states) {
    counts[s] += 1;
  }
  return { ...counts, total: states.length };
}
```

## The rule (Leadline, `features/core/states.feature`)

```gherkin
@proves:summarize @pattern:conservation
Rule: The counts per state sum to the number of entries
  Assumes: every state is one of the eight Leadline states
```

Pattern `conservation`: a total is preserved by the computation.

## Informal specification, one sentence at a time

1. Doc comment: "Counts per state."
2. Doc comment and rule: "The counts sum to the number of states given."
3. Assumes: every state is one of the eight Leadline states.

## Tests (the rule's scenario, `features/step_definitions/core.steps.ts`)

| states | expected |
|---|---|
| proved, proved, stale, missing, orphaned | the counts sum to 5; 2 are proved |

## Inputs and outputs

- Input: `states`, an array of the eight state strings, possibly empty.
- Output: a record of eight counts, one per state, and `total`.

## What the source leaves unspecified

- Behaviour on a string outside `STATES`: the type excludes it; the code would add a ninth key
  holding `NaN` and leave the eight counts alone.
