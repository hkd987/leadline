# Input

## Function under test

`export function isObject(value: unknown): value is JsonObject` in
`packages/core/src/json.ts` of the Leadline repository, revision `482abda`
(file SHA-256 `7fa9d6b1afc9b632f2da937c7be8b150828a69755f05318415a01e607abbc90d`), copied
unchanged as `json.ts`. It calls `Array.isArray` and nothing else.

```ts
/** A JSON value, as read from or written to disk by an adapter. */
export type Json = null | boolean | number | string | readonly Json[] | { readonly [key: string]: Json };
export type JsonObject = Readonly<Record<string, Json>>;

export function isObject(value: unknown): value is JsonObject {
  return typeof value === 'object' && value !== null && !Array.isArray(value);
}
```

## The rule (Leadline, `features/core/results.feature`)

```gherkin
@proves:isObject @pattern:total
Rule: Only objects that are neither null nor arrays count as JSON objects
  Assumes: the value is any JSON value
```

Pattern `total`: the function is defined on every input its precondition admits.

## Informal specification, one sentence at a time

1. Type comment: "A JSON value, as read from or written to disk by an adapter."
2. Rule: "Only objects that are neither null nor arrays count as JSON objects."
3. Assumes: the value is any JSON value.

## Tests (the rule's scenarios, `features/step_definitions/results.steps.ts`)

| value | `isObject` |
|---|---|
| `{}` | true |
| `{"a": 1}` | true |
| `null` | false |
| `[]` | false |
| `"text"` | false |
| `3` | false |
| `true` | false |

## Inputs and outputs

- Input: `value`, a JSON value: `null`, a boolean, a number, a string, an array or an object.
- Output: a boolean.

## What the source leaves unspecified

- Values that are not JSON (`undefined`, functions, symbols, bigints, class instances such as a
  `Date` or a `Map`): the parameter type is `unknown`, but the rule assumes a JSON value. The code
  gives `false` for every value whose `typeof` is not `'object'`, and `true` for any other
  non-array object, a `Date` or `Map` included.
