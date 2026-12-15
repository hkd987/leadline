# Input

## Function under test

`export function reader(value: JsonObject, at: string): Reader` in
`packages/core/src/json.ts` of the Leadline repository, revision `482abda`
(file SHA-256 `7fa9d6b1afc9b632f2da937c7be8b150828a69755f05318415a01e607abbc90d`), copied
unchanged as `json.ts`. It calls `isObject` (same file, proved separately on its own rule),
`Array.isArray`, `Number.isInteger`, `Number.isFinite`, `Array.prototype.includes` and
`Array.prototype.every`.

```ts
/** A JSON value, as read from or written to disk by an adapter. */
export type Json = null | boolean | number | string | readonly Json[] | { readonly [key: string]: Json };
export type JsonObject = Readonly<Record<string, Json>>;

export function isObject(value: unknown): value is JsonObject {
  return typeof value === 'object' && value !== null && !Array.isArray(value);
}

/** Collects decode errors for one object, each prefixed with the field path. */
export interface Reader {
  readonly errors: string[];
  string(key: string): string | undefined;
  optionalString(key: string): string | undefined;
  oneOf<T extends string>(key: string, allowed: readonly T[]): T | undefined;
  integer(key: string, min: number): number | undefined;
  optionalNumber(key: string, min: number): number | undefined;
  object(key: string): JsonObject | undefined;
  optionalObject(key: string): JsonObject | undefined;
  stringArray(key: string): readonly string[] | undefined;
  onlyKeys(allowed: readonly string[]): void;
}

export function reader(value: JsonObject, at: string): Reader {
  const errors: string[] = [];
  const here = (key: string): string => (at === '' ? key : `${at}.${key}`);
  /** Records an error for `key` when `valid` is false, and returns `valid`. */
  function check(key: string, valid: boolean, what: string): boolean {
    if (!valid) {
      errors.push(`${here(key)}: ${what}`);
    }
    return valid;
  }
  function optionalString(key: string): string | undefined {
    const v = value[key];
    return v === undefined ? undefined : check(key, typeof v === 'string' && v.length > 0, 'must be a non-empty string') ? (v as string) : undefined;
  }
  function optionalObject(key: string): JsonObject | undefined {
    const v = value[key];
    return v === undefined ? undefined : check(key, isObject(v), 'must be an object') ? (v as JsonObject) : undefined;
  }
  return {
    errors,
    optionalString,
    optionalObject,
    string: (key) => (check(key, key in value, 'is required') ? optionalString(key) : undefined),
    object: (key) => (check(key, key in value, 'is required') ? optionalObject(key) : undefined),
    oneOf: <T extends string>(key: string, allowed: readonly T[]): T | undefined => {
      const v = value[key];
      return check(key, (allowed as readonly unknown[]).includes(v), `must be one of: ${allowed.join(', ')}`) ? (v as T) : undefined;
    },
    integer: (key, min) => {
      const v = value[key];
      return check(key, typeof v === 'number' && Number.isInteger(v) && v >= min, `must be an integer of at least ${min}`) ? (v as number) : undefined;
    },
    optionalNumber: (key, min) => {
      const v = value[key];
      return v === undefined
        ? undefined
        : check(key, typeof v === 'number' && Number.isFinite(v) && v >= min, `must be a number of at least ${min}`)
          ? (v as number)
          : undefined;
    },
    stringArray: (key) => {
      const v = value[key];
      const valid = Array.isArray(v) && v.length > 0 && v.every((s) => typeof s === 'string' && s.length > 0);
      return check(key, valid, 'must be a non-empty list of non-empty strings') ? (v as readonly string[]) : undefined;
    },
    onlyKeys: (allowed) => {
      for (const key of Object.keys(value).sort()) {
        if (!allowed.includes(key)) {
          errors.push(`${here(key)}: is not a known field`);
        }
      }
    },
  };
}
```

## The rule (Leadline, `features/core/results.feature`)

```gherkin
@proves:reader @pattern:total
Rule: Each read returns a value or records exactly one error, unless an optional field is absent
  Assumes: the object is parsed JSON, so no field holds undefined
  Assumes: the field path is any string, and no key names a property every object inherits, such as toString or __proto__
```

Pattern `total`: the function is defined on every input its precondition admits.

The second Assumes line was "the field path and the keys are any strings" when the rule was
drafted. With that line the rule is false; see "What the source leaves unspecified".

## Informal specification, one sentence at a time

1. Doc comment: "Collects decode errors for one object, each prefixed with the field path."
2. Doc comment on `check`: "Records an error for `key` when `valid` is false, and returns
   `valid`."
3. Rule: "Each read returns a value or records exactly one error, unless an optional field is
   absent."
4. Assumes: the object is parsed JSON, so no field holds undefined.
5. Assumes: the field path is any string, and no key names a property every object inherits,
   such as `toString` or `__proto__`.

## Tests (the rule's scenarios, `features/step_definitions/results.steps.ts`)

| object | reads | returns | errors |
|---|---|---|---|
| `{"name": "fee", "count": -1}` | `string("name")`, `integer("count", 0)` | `"fee"`, `undefined` | `count: must be an integer of at least 0` |
| `{}` | `optionalString("note")` | `undefined` | none |

## Inputs and outputs

- Input: `value`, a parsed JSON object; `at`, the field path; then a sequence of reads, each
  with a key (and `allowed` for `oneOf`, `min` for `integer` and `optionalNumber`).
- Output: each read's return value; `errors`, the errors recorded so far.
- "Each read": the eight methods that take a key and return a value: `string`,
  `optionalString`, `oneOf`, `integer`, `optionalNumber`, `object`, `optionalObject`,
  `stringArray`. `onlyKeys` returns nothing and records one error per unknown key; it is not a
  read.

## What the source leaves unspecified

- Keys that name a property every object inherits. `key in value` and `value[key]` see
  `Object.prototype`, so for such a key a field absent from the JSON looks present:
  `reader(JSON.parse('{}'), '').optionalString('toString')` returns `undefined` and records
  `toString: must be a non-empty string`, although the optional field is absent; and
  `reader(JSON.parse('{}'), '').object('__proto__')` returns `Object.prototype` and records no
  error, although the required field is absent. Under the drafted Assumes line ("the keys are
  any strings") these break the rule; the rule now assumes no such key. Leadline's own keys are
  literals, none of them an inherited name.
- A field holding `undefined` (not JSON): `string`, `object` and `oneOf` then return `undefined`
  and record nothing, although the field is required. The first Assumes line excludes it.
- `oneOf` with `allowed` holding a non-string (the type forbids it): `undefined` among them lets
  an absent field through without an error.
- The text of each error is not part of the rule.
