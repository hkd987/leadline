# Input

## Function under test

`export function ok<T>(value: T)` and `export function err<E>(error: E)` in
`packages/core/src/result.ts` of the Leadline repository, revision `482abda`
(file SHA-256 `6f30c0167fe164b1fb3922031b90561b859cfac4045d70b2c78dac8d94bd1432`), copied
unchanged as `result.ts`. They call nothing.

```ts
/** A value or a typed failure. The core never throws; every failure is a value. */
export type Result<T, E> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly error: E };

export function ok<T>(value: T): { readonly ok: true; readonly value: T } {
  return { ok: true, value };
}

export function err<E>(error: E): { readonly ok: false; readonly error: E } {
  return { ok: false, error };
}
```

## The rule (Leadline, `features/core/results.feature`)

```gherkin
@proves:ok @proves:err @pattern:round-trip
Rule: A result keeps the value or error it wraps
  Assumes: the value and the error are any values
```

Pattern `round-trip`: what is wrapped is what comes back out.

## Informal specification, one sentence at a time

1. Doc comment: "A value or a typed failure."
2. Doc comment: "The core never throws; every failure is a value."
3. Rule: "A result keeps the value or error it wraps."
4. Assumes: the value and the error are any values.

## Tests (the rule's scenarios, `features/step_definitions/results.steps.ts`)

| call | expected |
|---|---|
| `ok("42")` | `{ ok: true, value: "42" }` |
| `err("no such file")` | `{ ok: false, error: "no such file" }` |

## Inputs and outputs

- Input: `value` (for `ok`) or `error` (for `err`), any value, `undefined` included.
- Output: a new object: `{ ok: true, value }` or `{ ok: false, error }`.

## What the source leaves unspecified

- Whether "keeps" means the same reference or an equal value: the code stores the reference,
  and the rule is stated here for the same reference (`Object.is`), which implies equality.
- Whether a success may also carry an `error` key (or a failure a `value` key): the types and
  the literals say no, and the rule is stated here with that.
