# Ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `errors: string[]`, only ever pushed onto by the closures | its length `ne`; a push is `ne := ne + 1` | exact for the count, which the rule speaks of; the text of each error (`here(key)`, `what`) is not modelled (see the report) |
| a reader used for many reads, `onlyKeys` included | one read from any count `ne ≥ 0` of errors already recorded | exact: no closure reads `errors`, so a read depends on earlier ones only through `ne` |
| the returned object of closures; the method called | the selector `m`, `0..7`, dispatching to the read's body | exact |
| `value: JsonObject`, `key: string`, `key in value` | `fk ≠ -1`: `fk` is -1 when the key is not in the object | exact under the Assumes: no key names an inherited property, so `key in value` means an own field |
| `value[key]` | `v`: -1 for `undefined`, else one integer per distinct value (identity) | exact: the reads return it unchanged or test it |
| `typeof v === 'string'`, `'number'`; `Array.isArray(v)`; `isObject(v)` | tests on the field's JSON kind `fk` (3, 2, 4; `isObject`'s proved encoding) | exact |
| `v.length > 0` (a string) | flag `nonEmpty` | over: any value, whatever the string |
| `Number.isInteger(v)`, `Number.isFinite(v)`, `v >= min` | flags `isInt`, `isFinite`, `atLeast` | over: any combination, also ones no number has (an integer that is not finite) |
| `v.length > 0 && v.every((s) => typeof s === 'string' && s.length > 0)` | flag `strList` | over: any value, whatever the array |
| `allowed.includes(v)`, `allowed: readonly T[]`, `T extends string` | flag `member`, 1 only for a string field (`pre`) | over: any membership for a string |
| `check(key, valid, what) ? a : b` | `checkThen valid a b`: `IF valid a (ne := ne + 1 ;; b)` | exact: `check` pushes once when `valid` is false and returns `valid` |
| `string` calling `optionalString`, `object` calling `optionalObject` | the callee's body inlined | exact: no recursion, no shared locals |
| `undefined` returned | -1 in `r` and `res` | exact: a present field's `v` is never -1 |
| `&&` in a test | `&&?` | exact: no test can fault, so short-circuiting changes nothing |
| no entry point | harness `main`: `res = <read>` from ten global inputs | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `0 ≤ m ≤ 7` | the rule's "each read": the `Reader` methods that take a key and return a value (`onlyKeys` returns nothing) |
| `pre`: `-1 ≤ fk ≤ 5` | Assumes: "the object is parsed JSON": each field is a JSON value |
| `pre`: `fk = -1 → v = -1`, `fk ≠ -1 → 0 ≤ v` | Assumes: "the object is parsed JSON, so no field holds undefined"; Assumes: "… no key names a property every object inherits, such as toString or __proto__" |
| `pre`: `member = 1 → fk = 3` | the type `allowed: readonly T[]`, `T extends string` |
| `pre`: `0 ≤ ne` | `errors` is an array; any earlier reads |
| `pre`: field path and key | not modelled: they only make the error text; Assumes: "the field path is any string" |
| `post`: optional read, absent field → `res = -1`, `ne` unchanged | rule: "unless an optional field is absent"; scenario "an absent optional field" |
| `post`: other read, absent field → `res = -1`, `ne + 1` | rule: "records exactly one error" (nothing to return); scenario: "count" is required |
| `post`: present field → (`res = v`, `ne` unchanged) or (`res = -1`, `ne + 1`) | rule: "Each read returns a value or records exactly one error" |
| no fault | pattern `total` |
| checks: `string("name")` → 10, no error; `integer("count", 0)` on -1 → `undefined`, one error; `optionalString("note")` on `{}` → `undefined`, no error | the rule's two scenarios |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, specification and interpreter checks
compiled and before the first proof attempt:

frozen: 48b13d117c16bcd304f6159e8d9343409ab7dac1fd42a1838671a6a2b09ad9e8
