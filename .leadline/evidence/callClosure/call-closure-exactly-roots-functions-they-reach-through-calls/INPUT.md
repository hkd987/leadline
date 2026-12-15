# Input

## Function under test

`export function callClosure(roots: readonly string[], calls: ReadonlyMap<string, readonly string[]>): readonly string[]`
in `packages/core/src/symbols.ts` of the Leadline repository, revision `482abda` (file SHA-256
`badf18139e8af8da16cf08de8f09d3bbba78b74944cfb67fbc3fcbfde480de1d`), copied unchanged as
`symbols.ts`. It calls nothing else in the repository.

```ts
/**
 * Every declaration reachable from `roots` through `calls`, roots included, sorted.
 * The source hash of a rule covers this set, so a change to a callee makes the proof stale.
 */
export function callClosure(roots: readonly string[], calls: ReadonlyMap<string, readonly string[]>): readonly string[] {
  const seen = new Set<string>();
  const pending = [...roots];
  for (let next = pending.pop(); next !== undefined; next = pending.pop()) {
    if (!seen.has(next)) {
      seen.add(next);
      pending.push(...(calls.get(next) ?? []));
    }
  }
  return [...seen].sort();
}
```

## The rule (Leadline, `features/core/symbols.feature`)

```gherkin
@proves:callClosure @pattern:bounds
Rule: The call closure is exactly the roots and the functions they reach through calls
  Assumes: function ids are compared as opaque strings
```

Pattern `bounds`: the result lies between two limits, here the roots and their callees below,
and the set they reach above.

## Informal specification, one sentence at a time

1. Doc comment: every declaration reachable from `roots` through `calls`, roots included,
   sorted.
2. Doc comment: the source hash of a rule covers this set, so a change to a callee makes the
   proof stale (why the function exists; it adds no condition on the result).
3. Rule: the call closure is exactly the roots and the functions they reach through calls.
4. Assumes: function ids are compared as opaque strings.

## Tests (the rule's scenario, `features/step_definitions/symbols.steps.ts`)

| calls | roots | expected |
|---|---|---|
| `a -> b, b -> c, c -> b, d -> a` | `a` | `a, b, c` |

## Inputs and outputs

- Input: `roots`, a list of ids (strings, repeats allowed); `calls`, a map from an id to the
  ids it calls, in order.
- Output: an array of ids, sorted by `.sort()`.

## What the source leaves unspecified

- "Reach through calls": read as the least set that holds the roots and every callee of its
  members (reflexive and transitive), which the doc comment's "roots included" confirms. The
  specification states it independently of the traversal (`Closed` in `Verify.lean`).
- Ids that are callees but not keys of `calls`: they call nothing (`?? []`).
- The sort order: `.sort()` without a comparator, by UTF-16 code units; the encoding numbers
  the ids in that order, so "sorted" is increasing codes.
