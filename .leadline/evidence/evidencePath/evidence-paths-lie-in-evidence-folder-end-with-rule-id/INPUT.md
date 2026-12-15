# Input

## Function under test

`export function evidencePath(symbol: string, ruleId: string): string` in
`packages/core/src/paths.ts` of the Leadline repository, revision `482abda` (file SHA-256
`49f6461c2b31c2bb075b826106ce94fd5fd8ea7b93dbacdcb886b5ba5a27a3d8`), copied unchanged as
`paths.ts`. It calls `symbolDir` from the same file, which calls `String.prototype.replace`.

```ts
export const EVIDENCE_DIR = '.leadline/evidence';

/** A symbol as a directory name: characters outside `A-Z a-z 0-9 . _ -` become `_`. */
export function symbolDir(symbol: string): string {
  return symbol.replace(/[^A-Za-z0-9._-]/gu, '_');
}

/** Where the evidence for one rule lives, relative to the config file's folder. */
export function evidencePath(symbol: string, ruleId: string): string {
  return `${EVIDENCE_DIR}/${symbolDir(symbol)}/${ruleId}`;
}
```

## The rule (Leadline, `features/core/paths.feature`)

```gherkin
@proves:evidencePath @pattern:bounds
Rule: Evidence paths lie in the evidence folder and end with the rule id
  Assumes: the symbol is not ".."
  Assumes: the rule id is lowercase ASCII words joined by single hyphens
```

Pattern `bounds`: every output lies within stated limits.

## Informal specification, one sentence at a time

1. Doc comment: the result is where the evidence for one rule lives, relative to the config
   file's folder.
2. Rule: the path lies in the evidence folder, `.leadline/evidence`.
3. Rule: the path ends with the rule id.
4. Assumes: the symbol is not `..`.
5. Assumes: the rule id is lowercase ASCII words joined by single hyphens (what `isRuleId`
   checks for an `@id` tag, `^[a-z0-9]+(-[a-z0-9]+)*$`, and what `slugify` produces).

## Tests (the rule's scenario, `features/step_definitions/paths.steps.ts`)

| symbol | rule id | path |
|---|---|---|
| `"calculateFee"` | `"fee-never-negative-never-exceeds-cap"` | `".leadline/evidence/calculateFee/fee-never-negative-never-exceeds-cap"` |

## Inputs and outputs

- Input: two strings, the symbol and the rule id.
- Output: one string, a relative path with `/` separators.

## What the source leaves unspecified

- What "lie in" means for a path that is a string: here, that resolving its `.`, `..` and empty
  segments never leaves `.leadline/evidence`. The segments after `.leadline/evidence` are the
  folder name and the rule id; neither may be `..` or hold a `/`.
- The symbol `..`: its folder name is `..`, and the path `.leadline/evidence/../<rule id>`
  names `.leadline/<rule id>`, outside the evidence folder. The parser accepts `@proves:..`.
