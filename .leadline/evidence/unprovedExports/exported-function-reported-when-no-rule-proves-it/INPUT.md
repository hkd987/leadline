# Input

## Function under test

`export function unprovedExports(scope: Scope, mode: Mode, functions: readonly DomainFunction[],
proved: ReadonlySet<string>): readonly Problem[]` in `packages/core/src/lint.ts` of the Leadline
repository, revision `482abda` (file SHA-256
`a33d3e2fe01e69ce307d0f4a4e010f97f2933ad64a4ebb2d11b20992714cd633`), copied unchanged as
`lint.ts`. It calls `Set.prototype.has`, `Array.prototype.filter` and `Array.prototype.map`.

```ts
/** A function found in the domain globs, whether or not a rule names it. */
export interface DomainFunction {
  /** Stable id, such as `src/domain/fee.ts#calculateFee`. */
  readonly id: string;
  readonly file: string;
  readonly line: number;
  readonly exported: boolean;
}

/**
 * With `policy.scope` "exported", each exported function in the domain globs that no rule proves:
 * a warning in advisory mode and an error in enforced mode, as a rule without evidence would be.
 * With "tagged", only the functions that rules name are checked, so there is nothing to report.
 */
export function unprovedExports(scope: Scope, mode: Mode, functions: readonly DomainFunction[], proved: ReadonlySet<string>): readonly Problem[] {
  if (scope === 'tagged') {
    return [];
  }
  return functions
    .filter((f) => f.exported && !proved.has(f.id))
    .map((f) => ({
      severity: mode === 'enforced' ? 'error' : 'warning',
      code: 'no-rule',
      message: `${f.id} is exported from the domain, but no rule proves it; policy.scope "exported" asks for a rule on each exported function`,
      location: { file: f.file, line: f.line },
    }));
}
```

`Scope` is `'tagged' | 'exported'` and `Mode` is `'advisory' | 'enforced'`
(`packages/core/src/model.ts`).

## The rule (Leadline, `features/core/lint.feature`)

```gherkin
@proves:unprovedExports @pattern:total @id:exported-function-reported-when-no-rule-proves-it
Rule: An exported domain function is reported exactly when the scope is exported and no rule proves it
  Assumes: function ids are compared as opaque strings
```

Pattern `total`: the function is defined on every input its precondition admits, and here it
also says exactly which inputs yield a problem.

## Informal specification, one sentence at a time

1. Rule: an exported domain function is reported exactly when the scope is exported and no rule
   proves it.
2. Assumes: function ids are compared as opaque strings.
3. Doc comment: with "exported", each exported function that no rule proves is reported; with
   "tagged", there is nothing to report.

## Tests (the rule's scenario, `features/step_definitions/lint.steps.ts`)

| functions | proved | scope | expected |
|---|---|---|---|
| exported `fee#calculateFee`, exported `fee#splitEvenly`, private `fee#helper` | `fee#calculateFee` | exported | only `fee#splitEvenly` |
| the same | the same | tagged | nothing |

## Inputs and outputs

- Input: a scope, a mode, a list of domain functions and a set of proved ids.
- Output: a list of problems, one per function reported, in the order of `functions`.

## What the source leaves unspecified

- Whether a function listed twice is reported twice: `filter` keeps each entry on its own, so two
  entries are two problems. The encoding follows this (one problem per position).
- The problem's severity, code, message and location: fixed by the code, not by the rule.
