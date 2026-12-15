# Input

## Function under test

`export function parseSymbolRef(text: string): Result<SymbolRef, string>`
in `packages/core/src/symbols.ts` of the Leadline repository, revision `482abda` (file SHA-256
`badf18139e8af8da16cf08de8f09d3bbba78b74944cfb67fbc3fcbfde480de1d`), copied unchanged as
`symbols.ts`. It calls `ok` and `err` from `packages/core/src/result.ts`, which build
`{ ok: true, value }` and `{ ok: false, error }`.

```ts
/** A `@proves` symbol reference: `name`, `module.name`, or `Class.method(long,int)`. */
export interface SymbolRef {
  readonly path: readonly string[];
  /** Parameter types, when the reference carries a signature (Java overloads). */
  readonly signature?: readonly string[];
}

export function parseSymbolRef(text: string): Result<SymbolRef, string> {
  const match = /^([^()]+?)(?:\(([^()]*)\))?$/u.exec(text);
  const head = match?.[1];
  if (head === undefined) {
    return err(`"${text}" is not a symbol reference; expected name, module.name or Class.method(type, ...).`);
  }
  const path = head.split('.');
  if (path.some((p) => !/^[\p{L}_$][\p{L}\p{N}_$]*$/u.test(p))) {
    return err(`"${text}" is not a symbol reference; each dotted part must be an identifier.`);
  }
  const params = match?.[2];
  if (params === undefined) {
    return ok({ path });
  }
  const signature = params.length === 0 ? [] : params.split(',').map((p) => p.replace(/\s+/gu, ''));
  return ok({ path, signature });
}
```

## The rule (Leadline, `features/core/symbols.feature`)

```gherkin
@proves:parseSymbolRef @pattern:bounds
Rule: Each part of a parsed symbol reference is non-empty and holds no dot or parenthesis
  Assumes: the reference is any string
```

Pattern `bounds`: what a result may hold, here the parts of a successful parse.

## Informal specification, one sentence at a time

1. Doc comment on `SymbolRef`: a `@proves` symbol reference is `name`, `module.name`, or
   `Class.method(long,int)`.
2. Doc comment on `signature`: the parameter types, when the reference carries a signature.
3. Error message: each dotted part must be an identifier.
4. Rule: each part of a parsed symbol reference is non-empty and holds no dot or parenthesis.
5. Assumes: the reference is any string.

## Tests (the rule's scenario, `features/step_definitions/symbols.steps.ts`)

| reference | expected |
|---|---|
| `Fees.lateFee(int, int)` | parts `Fees, lateFee`, signature `int, int` |

## Inputs and outputs

- Input: `text`, any string.
- Output: `ok` with the path (the dotted parts before any signature) and, when the text ends in a
  parenthesised list, the signature; or `err` with a message.

## What the source leaves unspecified

- Which strings are "parts": the scenario calls the path's elements the parts and names the
  signature apart, and the error message speaks of "each dotted part". The rule is read as being
  about the path. The signature's entries are not parts in this sense: they may hold dots
  (`f(java.lang.String)` gives `java.lang.String`) and may be empty (`f(int,)` gives `int` and
  an empty string, `f( )` one empty string), which the rule does not exclude.
- What counts as an identifier: the Unicode classes `\p{L}` and `\p{N}` of the engine. The rule
  does not depend on them, and the encoding lets them answer either way.
