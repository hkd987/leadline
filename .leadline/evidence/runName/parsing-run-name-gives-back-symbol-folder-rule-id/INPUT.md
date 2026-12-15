# Input

## Functions under test

`export function runName(symbol: string, ruleId: string): string` and
`export function parseRunName(name: string): { readonly symbolDir: string; readonly ruleId: string } | undefined`
in `packages/core/src/paths.ts` of the Leadline repository, revision `482abda` (file SHA-256
`49f6461c2b31c2bb075b826106ce94fd5fd8ea7b93dbacdcb886b5ba5a27a3d8`), copied unchanged as
`paths.ts`. `runName` calls `symbolDir` from the same file, which calls
`String.prototype.replace`; `parseRunName` calls `String.prototype.lastIndexOf` and
`String.prototype.slice`.

```ts
/** A symbol as a directory name: characters outside `A-Z a-z 0-9 . _ -` become `_`. */
export function symbolDir(symbol: string): string {
  return symbol.replace(/[^A-Za-z0-9._-]/gu, '_');
}

const RUN_SEPARATOR = '--';

/** The Breeze run name the skill uses for one rule, so `record` can tell which rule a run is for. */
export function runName(symbol: string, ruleId: string): string {
  return `${symbolDir(symbol)}${RUN_SEPARATOR}${ruleId}`;
}

/** Splits a run name made by `runName`. Rule ids never contain `--`, so the last separator splits. */
export function parseRunName(name: string): { readonly symbolDir: string; readonly ruleId: string } | undefined {
  const at = name.lastIndexOf(RUN_SEPARATOR);
  if (at <= 0 || at + RUN_SEPARATOR.length >= name.length) {
    return undefined;
  }
  return { symbolDir: name.slice(0, at), ruleId: name.slice(at + RUN_SEPARATOR.length) };
}
```

## The rule (Leadline, `features/core/paths.feature`)

```gherkin
@proves:runName @proves:parseRunName @pattern:round-trip
Rule: Parsing a run name gives back its symbol folder and rule id
  Assumes: the symbol is not empty
  Assumes: the rule id is lowercase ASCII words joined by single hyphens
```

Pattern `round-trip`: decoding an encoded value gives the value back.

## Informal specification, one sentence at a time

1. Doc comment: `runName` is the Breeze run name for one rule, so `record` can tell which rule a
   run is for.
2. Doc comment: `parseRunName` splits a run name made by `runName`.
3. Doc comment: rule ids never contain `--`, so the last separator splits.
4. Rule: parsing a run name gives back its symbol folder (`symbolDir(symbol)`) and rule id.
5. Assumes: the symbol is not empty.
6. Assumes: the rule id is lowercase ASCII words joined by single hyphens.

## Tests (the rule's scenario, `features/step_definitions/paths.steps.ts`)

| symbol | rule id | symbol folder | rule id parsed |
|---|---|---|---|
| `"Fees.lateFee(int)"` | `"late-fee-never-decreases"` | `"Fees.lateFee_int_"` | `"late-fee-never-decreases"` |

## Inputs and outputs

- Input: two strings, the symbol and the rule id.
- Output: the run name (a string), and its parse: `undefined` or two strings.

## What the source leaves unspecified

- Symbol folders may end with `-` or hold `--` (`"a-"`, `"x(y)--z"` give `"a-"`, `"x_y_--z"`);
  the last separator still splits correctly, because the rule id neither starts with `-` nor
  holds `--`.
- An empty symbol gives a name starting with `--`, which does not parse (`at = 0`).
