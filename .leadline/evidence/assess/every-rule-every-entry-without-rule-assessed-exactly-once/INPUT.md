# Input

## Function under test

`export function assess(input: AssessInput): readonly Assessment[]` in
`packages/core/src/state.ts` of the Leadline repository, revision `482abda`
(file SHA-256 `b8d2c46a989848adaf96d78afc69beb7fa9120fb37968775d5dcb699cd6d400e`),
copied unchanged as `state.ts`. It calls `ruleKey` in `packages/core/src/gherkin.ts`
(file SHA-256 `312a09d106b95dc7118384a57c543e101062b0f866de4c2cc548f4b6f250338e`),
copied unchanged as `gherkin.ts`, and `classifyEntry` and `staleReasons`, both in `state.ts`.

```ts
export interface AssessInput {
  readonly rules: readonly Rule[];
  /** Current hashes per rule key; a missing key means the symbol did not resolve. */
  readonly current: ReadonlyMap<string, Hashes>;
  readonly entries: readonly Entry[];
  /** Re-check results per rule key; a missing key means not run. */
  readonly rechecks: ReadonlyMap<string, Recheck>;
}

export function assess(input: AssessInput): readonly Assessment[] {
  const entries = new Map(input.entries.map((e) => [ruleKey(e), e]));
  const out: Assessment[] = [];
  for (const rule of input.rules) {
    const key = ruleKey(rule);
    const current = input.current.get(key);
    const entry = entries.get(key);
    entries.delete(key);
    const state = classifyEntry({ kind: 'rule', current, entry, recheck: input.rechecks.get(key) ?? 'not-run' });
    const reasons = state === 'stale' && entry !== undefined && current !== undefined ? staleReasons(entry, current) : [];
    out.push({ key, state, rule, ...(entry === undefined ? {} : { entry }), reasons });
  }
  for (const [key, entry] of entries) {
    out.push({ key, state: 'orphaned', entry, reasons: ['no rule with this symbol and rule id exists'] });
  }
  return out.sort((a, b) => (a.key < b.key ? -1 : a.key > b.key ? 1 : 0));
}
```

```ts
/** The key that pairs a rule with its evidence: primary symbol and rule id. */
export function ruleKey(rule: { readonly symbol: string; readonly ruleId: string }): string {
  return `${rule.symbol}#${rule.ruleId}`;
}
```

## The rule (Leadline, `features/core/states.feature`)

```gherkin
@proves:assess @pattern:conservation
Rule: Every rule and every entry without a rule is assessed exactly once
  Assumes: no two rules share a key, and no two entries share a key
  Assumes: hashes are compared as opaque strings
```

Pattern `conservation`: what goes in is accounted for in what comes out. Here each rule and
each entry that no rule claims comes out as exactly one assessment, and nothing else does.

## Informal specification, one sentence at a time

1. Rule: "Every rule … is assessed exactly once": each rule's key is the key of exactly one
   assessment.
2. Rule: "… and every entry without a rule is assessed exactly once": each entry whose key is
   no rule's is the key of exactly one assessment.
3. Pattern `conservation`: no assessment has a key that is neither a rule's nor an entry's.
4. Assumes: no two rules share a key, and no two entries share a key.
5. Assumes: hashes are compared as opaque strings (only equality matters).

## Tests (the rule's scenario, `features/step_definitions/states.steps.ts`)

| rules | evidence | assessments |
|---|---|---|
| `fee#a`, `fee#b` | proved, for `fee#b` and `old#c` | `fee#a missing, fee#b proved, old#c orphaned` |

## Inputs and outputs

- Inputs: the rules and the entries (through their keys), the current hashes and the re-check
  results per key.
- Output: the assessments, sorted by key; each has a key, a state, its rule and entry when there
  are any, and the reasons.

## What the source leaves unspecified

- What happens when two rules or two entries share a key: the Assumes line rules it out. (Run
  natively, two rules with one key give two assessments, and the entry goes with the first; two
  entries with one key leave one in the `Map`, the later one.)
- The order of the assessments is by key; the rule does not ask for it, and the encoding keeps
  the sort.
