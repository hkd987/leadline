# Input

## Function under test

`export function staleReasons(entry: Entry, current: Hashes): readonly string[]` in
`packages/core/src/state.ts` of the Leadline repository, revision `482abda`
(file SHA-256 `b8d2c46a989848adaf96d78afc69beb7fa9120fb37968775d5dcb699cd6d400e`),
copied unchanged as `state.ts`. It calls nothing.

```ts
export interface Hashes {
  readonly sourceHash: string;
  readonly ruleHash: string;
}

/** Why evidence is stale, in plain words. Empty when it is not. */
export function staleReasons(entry: Entry, current: Hashes): readonly string[] {
  return [
    ...(entry.sourceHash === current.sourceHash ? [] : ['the function or a function it calls changed']),
    ...(entry.ruleHash === current.ruleHash ? [] : ['the rule or its Assumes: lines changed']),
  ];
}
```

`Entry` (`packages/core/src/model.ts`) has many fields; `staleReasons` reads only `sourceHash`
and `ruleHash`, both strings.

## The rule (Leadline, `features/core/states.feature`)

```gherkin
@proves:staleReasons @pattern:conservation
Rule: Stale evidence gets one reason for each hash that changed
  Assumes: hashes are compared as opaque strings
```

Pattern `conservation`: what goes in is accounted for in what comes out. Here each changed hash
comes out as one reason, and nothing else does.

## Informal specification, one sentence at a time

1. Rule: "Stale evidence gets one reason for each hash that changed": the number of reasons is the
   number of changed hashes, and each changed hash has its own reason.
2. Assumes: hashes are compared as opaque strings (only equality matters).
3. Doc comment: "Why evidence is stale, in plain words. Empty when it is not."

## Tests (the rule's scenario, `features/step_definitions/states.steps.ts`)

| entry hashes (source, rule) | current hashes | reasons |
|---|---|---|
| `sha256:a`, `sha256:r` | `sha256:b`, `sha256:s` | 2 |

## Inputs and outputs

- Inputs: the entry's `sourceHash` and `ruleHash`, and the current ones.
- Output: the returned array of reasons.

## What the source leaves unspecified

- The order of the reasons; the code gives the source reason first, and the spec takes that order.
- Whether evidence whose hashes did not change counts as stale: the function returns no reason
  then, as the doc comment says.
