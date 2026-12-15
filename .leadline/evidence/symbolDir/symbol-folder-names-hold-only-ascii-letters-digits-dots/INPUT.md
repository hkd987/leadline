# Input

## Function under test

`export function symbolDir(symbol: string): string` in `packages/core/src/paths.ts` of the
Leadline repository, revision `482abda` (file SHA-256
`49f6461c2b31c2bb075b826106ce94fd5fd8ea7b93dbacdcb886b5ba5a27a3d8`), copied unchanged as
`paths.ts`. It calls `String.prototype.replace` with a regular expression.

```ts
/** A symbol as a directory name: characters outside `A-Z a-z 0-9 . _ -` become `_`. */
export function symbolDir(symbol: string): string {
  return symbol.replace(/[^A-Za-z0-9._-]/gu, '_');
}
```

## The rule (Leadline, `features/core/paths.feature`)

```gherkin
@proves:symbolDir @pattern:bounds
Rule: Symbol folder names hold only ASCII letters, digits, dots, underscores and hyphens
  Assumes: the symbol is any string
```

Pattern `bounds`: every output lies within stated limits.

## Informal specification, one sentence at a time

1. Doc comment: the result is the symbol as a directory name.
2. Doc comment: characters outside `A-Z a-z 0-9 . _ -` become `_`.
3. Rule: the folder name holds only ASCII letters, digits, dots, underscores and hyphens.
4. Assumes: the symbol is any string.

## Tests (the rule's scenario, `features/step_definitions/paths.steps.ts`)

| symbol | folder name |
|---|---|
| `"Fees.lateFee(int,int)"` | `"Fees.lateFee_int_int_"` |

## Inputs and outputs

- Input: one string.
- Output: one string.

## What the source leaves unspecified

- What "character" means: with the `u` flag the expression matches code points, so a surrogate
  pair becomes one `_` and a lone surrogate becomes one `_`.
- Whether two symbols may share a folder name: they may (`a(b` and `a)b` both give `a_b`); the
  rule does not ask otherwise.
