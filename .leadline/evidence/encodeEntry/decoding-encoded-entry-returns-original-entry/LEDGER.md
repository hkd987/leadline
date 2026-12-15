# entry.ts (`encodeEntry`, `decodeEntry`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| strings of an `Entry` and of the JSON object | one integer per distinct string: `""` is 0, the allowed values 1 to 14 (`LANGUAGES`, `PATTERNS`, `RESULTS`, `LANES` in order), any other string at least 15 | exact: strings are only copied, compared with the allowed values, and tested for being empty |
| `durationSeconds` (a finite number) | one integer per distinct number, at least 0 exactly when the number is at least 0 | exact on finite numbers; `NaN` and the infinities are outside the domain (Assumes) |
| `schemaVersion` | the number itself | exact |
| `undefined`, and a key the object lacks | -1 | exact for optional fields; a required field that is `undefined` (outside its type) is not represented |
| `counterexample?`, `signOff?` | a code, -1 absent or 1 present, and the nested fields (`regressionTest?`, `note?`: -1 absent) | exact |
| `encodeEntry`: the object literal and each `if (x !== undefined) out[k] = x` | `o.k := e.k` for each key in the source's order; an absent field stays absent (-1) | exact |
| the JSON object | one global per key of `ENTRY_KEYS` (`o.*`) and of the two nested objects (`cx.*`, `so.*`) | exact on the encoder's output: it writes only these keys, each with a string, number or object as the decoder expects |
| `isObject(value)`, `typeof` checks, `isObject` in `optionalObject`, `r.onlyKeys(…)` | not encoded | exact on the encoder's output: they always pass on it (previous row) |
| `Number.isFinite(v)` in `optionalNumber` | not encoded | exact on the domain: every represented number is finite |
| `reader(value, at)`: `string`, `optionalString`, `oneOf`, `optionalNumber`, `optionalObject` | procedures `str`, `optStr`, `oneOf` (with the allowed codes `lo..hi`), `optNum`, `optObj`, given the value at the key; they return the value, -1 for `undefined` without an error, -2 for `undefined` with one error | exact: each failing `check` records exactly one error and yields `undefined` |
| `errors` (array of messages) | their number: `ne`, `cxErrors`, `soErrors` | exact for the result's kind and value; the messages are not modelled, and `err(errors)` is `d.ok := 0` |
| `decodeCounterexample`, `decodeSignOff` | inlined in the branch where the object is present; status -1 undefined, 0 `err`, 1 `ok` | exact |
| `...(x === undefined ? {} : { k: x })` and `...(cx?.ok === true ? { counterexample } : {})` | `d.k := x` (-1 is absent); `d.counterexample := status` (only -1 or 1 reach `ok`) | exact |
| `return ok({...})` / `return err(...)` | globals `d.*` and `d.ok` 1 / 0 | exact |
| `decodeEntry(encodeEntry(entry))` | harness `main`: `encodeEntry`'s body, then `decodeEntry`'s on its result | exact |
| the scenarios' `JSON.parse(JSON.stringify(…))` between the calls | not encoded | outside the functions under test; on these values (strings, finite numbers, plain objects) it returns an equal object, except that -0 becomes 0, which `assert.deepEqual` still treats as equal |

## Spec

| conjunct | source |
|---|---|
| `pre`: `schemaVersion` 1; every string non-empty; `language`, `pattern`, `result`, `lane` among the allowed values; optional fields absent or well formed | Assumes: "the entry is well formed: non-empty strings, a known language, pattern, result and lane, and schemaVersion 1" |
| `pre`: a duration, when present, at least 0 | Assumes: "a duration, when present, is a finite number of at least 0" (added in this run: without it the rule is false, since `decodeEntry` rejects a negative duration that `encodeEntry` writes) |
| `post`: `d.ok` is 1, every decoded field equals the original, and each optional field, nested ones included, is absent exactly when it is absent in the original | rule: "Decoding an encoded entry returns the original entry" (pattern `round-trip`); `assert.deepEqual(decoded, entry)` in the scenarios |
| checks: the scenarios' proved entry for "calculateFee" and refuted entry for "slot" with a counterexample decode to themselves; so does an entry with every optional field; an empty string, a language outside `LANGUAGES`, a negative duration, an empty nested string and `schemaVersion` 0 or 2 give `err` | the rule's two scenarios, and one case per kind of check |

## Frozen

Taken with `breeze-freeze Verify.lean` after the interpreter checks and the native-run check
compiled, and before the first proof attempt:

frozen: 6e82740f662942490debe46b01c6d6597064d5db84a0d77561f1169b76c41619
