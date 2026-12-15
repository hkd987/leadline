# Input

## Function under test

`export function classifyEntry(observation: Observation): State` in
`packages/core/src/state.ts` of the Leadline repository, revision `89b507b`
(file SHA-256 `b8d2c46a989848adaf96d78afc69beb7fa9120fb37968775d5dcb699cd6d400e`), copied unchanged as `state.ts`. It calls nothing.

```ts
export type Recheck = 'passed' | 'failed' | 'not-run';

export interface Hashes {
  readonly sourceHash: string;
  readonly ruleHash: string;
}

/**
 * One rule as it stands now, with its evidence if any, or one piece of evidence
 * whose rule no longer exists.
 */
export type Observation =
  | {
      readonly kind: 'rule';
      /** Current hashes; undefined when the rule's symbol does not resolve to a function. */
      readonly current: Hashes | undefined;
      readonly entry: Entry | undefined;
      readonly recheck: Recheck;
    }
  | { readonly kind: 'orphan'; readonly entry: Entry };

/** Every observation yields exactly one state. */
export function classifyEntry(observation: Observation): State {
  if (observation.kind === 'orphan') {
    return 'orphaned';
  }
  const { current, entry, recheck } = observation;
  if (current === undefined) {
    return 'unresolved';
  }
  if (entry === undefined) {
    return 'missing';
  }
  if (entry.sourceHash !== current.sourceHash || entry.ruleHash !== current.ruleHash) {
    return 'stale';
  }
  if (recheck === 'failed') {
    return 'recheck-failed';
  }
  return entry.result;
}
```

`Entry.result` is `'proved' | 'refuted' | 'inconclusive'` (`packages/core/src/model.ts`).

## The rule (Leadline, `features/core/states.feature`)

```gherkin
@proves:classifyEntry @pattern:total
Rule: Every observation yields exactly one state
  Assumes: hashes are compared as opaque strings
  Assumes: an observation is a rule with optional current hashes, optional evidence and a re-check result, or orphaned evidence
```

Pattern `total`: the function is defined on every input its precondition admits.

## Informal specification, one sentence at a time

1. Doc comment and rule: "Every observation yields exactly one state."
2. Assumes: hashes are compared as opaque strings.
3. Assumes: an observation is a rule with optional current hashes, optional evidence and a
   re-check result, or orphaned evidence.

## Tests (the rule's scenarios, `features/step_definitions/core.steps.ts`)

| observation | expected |
|---|---|
| a resolving rule, no evidence | missing |
| a resolving rule, proved evidence for an older version of the function | stale |
| a resolving rule, proved evidence for the current function, re-check failed | recheck-failed |

## Inputs and outputs

- Input: one `Observation`.
- Output: one `State`.

## What the source leaves unspecified

- Which state wins when several apply: the order of the checks decides (orphaned, unresolved,
  missing, stale, recheck-failed, then the recorded result). The rule claims only that some
  state is returned.
