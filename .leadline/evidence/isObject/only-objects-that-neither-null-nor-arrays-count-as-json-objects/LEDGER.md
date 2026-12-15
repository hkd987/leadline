# Ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `value: unknown`, a JSON value (Assumes) | its kind: `null` 0, boolean 1, number 2, string 3, array 4, object 5 | exact: `isObject` reads nothing but the kind |
| `typeof value === 'object'` | the kind is 0, 4 or 5 | exact: `typeof` gives `'object'` for `null`, arrays and objects, and `'boolean'`, `'number'`, `'string'` for the other JSON kinds |
| `value !== null` | the kind is not 0 | exact |
| `!Array.isArray(value)` | the kind is not 4 | exact |
| `a && b && c` | `&&?` | exact: no test can fault, so short-circuiting changes nothing |
| returned `boolean` | 1 for `true`, 0 for `false` | exact |
| no entry point | harness `main`: `res = isObject(kind)` from one global input | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `0 ≤ kind ≤ 5` | Assumes: "the value is any JSON value"; the `Json` type |
| `post`: `res` is 0 or 1 | the return type `value is JsonObject`, a boolean |
| `post`: `res = 1 → kind = 5` | rule: "Only objects that are neither null nor arrays count as JSON objects" |
| `post`: `kind = 5 → res = 1` | rule: an object that is neither null nor an array counts (pattern `total`: every JSON value gets an answer) |
| no fault | pattern `total` |
| checks: `{}` 5 → 1; `null` 0, `[]` 4, `"text"` 3, `3` 2, `true` 1 → 0 | the rule's scenario, one row per kind |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, specification and interpreter checks
compiled and before the first proof attempt:

frozen: 62a0770832921d54b9c0e68b38591eab75da2a0095dbc9d9ae7366721b8f0680
