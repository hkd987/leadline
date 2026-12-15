# Input

## Function under test

`export function matchSymbol<D extends Declaration>(ref: SymbolRef, declarations: readonly D[]): Result<D, MatchFailure>`
in `packages/core/src/symbols.ts` of the Leadline repository, revision `482abda` (file SHA-256
`badf18139e8af8da16cf08de8f09d3bbba78b74944cfb67fbc3fcbfde480de1d`), copied unchanged as
`symbols.ts`. It calls `endsWith` and `sameSignature` from the same file, and `ok` and `err`
from `packages/core/src/result.ts`, which build `{ ok: true, value }` and `{ ok: false, error }`.

```ts
/** A function or method found in the domain sources by a language adapter. */
export interface Declaration {
  /** Stable id, such as `src/domain/fee.ts#calculateFee`. */
  readonly id: string;
  /** Qualifying path, outermost first: module path segments, enclosing classes, then the name. */
  readonly qualifiedPath: readonly string[];
  readonly parameterTypes: readonly string[];
}

function endsWith(full: readonly string[], suffix: readonly string[]): boolean {
  if (suffix.length > full.length) {
    return false;
  }
  const offset = full.length - suffix.length;
  return suffix.every((part, i) => full[offset + i] === part);
}

function sameSignature(a: readonly string[], b: readonly string[]): boolean {
  return a.length === b.length && a.every((t, i) => t === b[i]);
}

export type MatchFailure = { readonly kind: 'none' } | { readonly kind: 'ambiguous'; readonly candidates: readonly string[] };

/** Resolves a reference to exactly one declaration, or says why it cannot. */
export function matchSymbol<D extends Declaration>(ref: SymbolRef, declarations: readonly D[]): Result<D, MatchFailure> {
  const matches = declarations.filter(
    (d) => endsWith(d.qualifiedPath, ref.path) && (ref.signature === undefined || sameSignature(ref.signature, d.parameterTypes)),
  );
  const [only] = matches;
  if (only === undefined) {
    return err({ kind: 'none' });
  }
  if (matches.length > 1) {
    return err({ kind: 'ambiguous', candidates: matches.map((m) => m.id).sort() });
  }
  return ok(only);
}

```

## The rule (Leadline, `features/core/symbols.feature`)

```gherkin
@proves:matchSymbol @pattern:total
Rule: A reference resolves only when exactly one declaration matches it
  Assumes: declaration paths and parameter types are compared as opaque strings
```

Pattern `total`: every input gets exactly one of the outcomes the rule names.

## Informal specification, one sentence at a time

1. Doc comment on `SymbolRef` (above in the file): a `@proves` symbol reference is `name`,
   `module.name`, or `Class.method(long,int)`; `signature` holds the parameter types when the
   reference carries one.
2. Doc comment on `Declaration.qualifiedPath`: the qualifying path, outermost first: module path
   segments, enclosing classes, then the name.
3. Doc comment: `matchSymbol` resolves a reference to exactly one declaration, or says why it
   cannot.
4. Rule: a reference resolves only when exactly one declaration matches it.
5. Assumes: declaration paths and parameter types are compared as opaque strings.

## Tests (the rule's scenario, `features/step_definitions/symbols.steps.ts`)

| declarations | reference | expected |
|---|---|---|
| `Fees.lateFee(int)`, `Fees.lateFee(int,int)` | `lateFee` | ambiguous |
| same | `lateFee(int)` | resolves to `Fees.lateFee(int)` |
| same | `fee` | matches nothing |

## Inputs and outputs

- Input: `ref`, a path (strings) and an optional signature (strings); `declarations`, each with
  an `id`, a `qualifiedPath` and `parameterTypes` (strings).
- Output: `ok` with one of the declarations, or `err` with `{ kind: 'none' }` or
  `{ kind: 'ambiguous', candidates }` (the sorted ids of the matches).

## What the source leaves unspecified

- What "matches" means: read from the code, a declaration matches when its path ends with the
  reference's path and, if the reference has a signature, its parameter types equal it. The
  specification states that independently of the loops (`Ends`, `Same` in `Verify.lean`).
- The candidate list of an ambiguous reference: the rule says nothing about it, and it is not
  encoded.
