# Input

## Function under test

`export function resolveRelative(fromFile: string, specifier: string): string` in
`packages/core/src/lint.ts` of the Leadline repository, revision `482abda` (file SHA-256
`a33d3e2fe01e69ce307d0f4a4e010f97f2933ad64a4ebb2d11b20992714cd633`), copied unchanged as
`lint.ts`. It calls `String.prototype.split`, `Array.prototype.slice`, `push`, `pop` and `join`.

```ts
/** Joins a relative module specifier onto a file's folder, normalizing `.` and `..`. */
export function resolveRelative(fromFile: string, specifier: string): string {
  const parts = fromFile.split('/').slice(0, -1);
  for (const part of specifier.split('/')) {
    if (part === '..') {
      parts.pop();
    } else if (part !== '.' && part !== '') {
      parts.push(part);
    }
  }
  return parts.join('/');
}
```

## The rule (Leadline, `features/core/lint.feature`)

```gherkin
@proves:resolveRelative @pattern:bounds
Rule: A resolved import path holds no . or .. segment
  Assumes: the importing file's path holds no . or .. segment
  Assumes: the specifier is any string
```

Pattern `bounds`: the function stays within its bounds; here, what it returns stays within the
paths that hold no `.` or `..` segment.

## Informal specification, one sentence at a time

1. Doc comment: joins a relative module specifier onto a file's folder, normalizing `.` and `..`.
2. Rule: a resolved import path holds no `.` or `..` segment.
3. Assumes: the importing file's path holds no `.` or `..` segment.
4. Assumes: the specifier is any string.

## Tests

The rule's scenario (`features/step_definitions/lint.steps.ts`) and the unit tests
(`packages/core/src/lint.test.ts`):

| fromFile | specifier | expected |
|---|---|---|
| `src/domain/fees/fee.ts` | `./../adapters/db` | `src/domain/adapters/db` |
| `src/domain/fee.ts` | `./tiers.ts` | `src/domain/tiers.ts` |
| `src/domain/fee.ts` | `../adapters/db` | `src/adapters/db` |
| `src/domain/a/fee.ts` | `../../x/./y` | `src/x/y` |
| `fee.ts` | `.` | `` (empty) |

## Inputs and outputs

- Input: two strings, the importing file's path and the import's specifier.
- Output: a string, the path the specifier names.

## What the source leaves unspecified

- `..` past the first folder: `pop` on an empty array does nothing, so the path stops at the top.
- Empty segments: those of the specifier are skipped; those of `fromFile` (a leading `/`, a `//`)
  are kept. The rule says nothing about them.
