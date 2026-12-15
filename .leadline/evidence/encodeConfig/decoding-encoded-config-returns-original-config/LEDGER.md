# config.ts (`encodeConfig`, `decodeConfig`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| strings of a `Config` and of the JSON object | one integer per distinct string: `""` is 0, `MODES` 1 and 2, `SCOPES` 3 and 4, any other string at least 5 | exact: strings are only copied, compared with the allowed values, and tested for being empty |
| `schemaVersion`, `minRulesPerFunction`, `budgetMinutesPerRule` | the number itself, an integer | exact on the domain: the Assumes make the last two integers, and `schemaVersion` has the type `1` |
| `Number.isInteger(v)` in `integer` | not encoded | exact on the domain: every represented number is an integer |
| `readonly string[]` (`features`, each language's globs) | a slice `s[lo..hi)` of one global array of string codes; the pair `(lo, hi)` is the reference | exact: the encoder and the decoder pass each list on without copying it (`domain[language] = globs`, `features`, `stringArray` returning `v`), so the decoded list is the original one |
| `domain: Partial<Record<Language, …>>` | one flag per language of `LANGUAGES`: 0 absent, 1 present with its slice | exact: under `exactOptionalPropertyTypes` a present key never holds `undefined` |
| `encodeConfig`: the loop over `LANGUAGES` with `if (globs !== undefined) domain[language] = globs`, and the object literal | `o.k := c.k` for every key, a language's flag and slice included; an absent language stays absent (0) | exact |
| the JSON object | one global per key (`o.*`), the nested `domain`, `codeProof` and `policy` flattened | exact on the encoder's output: it writes every key whatever the config, each with a number, a string, a list or an object as the decoder expects |
| `isObject(value)`, `Array.isArray`, the `typeof` checks, `isObject` in `object` and `optionalObject`, `'key' in value` (and the defaults they guard), `r.onlyKeys(…)` | not encoded | exact on the encoder's output: they always pass on it (previous row), so the defaults are never taken and no unknown key is reported |
| `reader(value, at)`: `string`, `oneOf`, `integer` | procedures `str`, `oneOf` (with the allowed codes `lo..hi`), `integer` (with `min`), given the value at the key; they return the value, or -2 for `undefined` with one error | exact: each failing `check` records exactly one error and yields `undefined`; "is required" cannot fail on the encoder's output |
| `stringArray(key)` | procedure `strArr(lo, hi)`: -2 when the slice is empty, else a loop over it that sets `bad` on an empty string; -2 when `bad`, else 1 | exact: `v.every(…)` stops at the first empty string, the loop does not, and the test has no side effect; a non-string element is not represented (outside the type) |
| `errors` (array of messages) | their number: `ne` (the top-level reader, with `codeProof`'s pushed into it), `de` (`decodeDomain`), `pe` (`decodePolicy`) | exact for the result's kind and value; the messages are not modelled, and `err(errors)` is `d.ok := 0` |
| `decodeDomain`'s result object and `Object.keys(domain).length === 0` | locals `ts`, `java`, `py` (0 absent, 1 present); the length is their sum | exact |
| `decodePolicy`'s `mode ?? DEFAULT_POLICY.mode` (and the same for the other two) | after an error, the local takes the default's code | exact |
| `return ok({...})` / `return err(...)` | globals `d.*` and `d.ok` 1 / 0; a decoded language's slice is `d.<language>.lo/hi`, meaningful when its flag is 1 | exact |
| `decodeConfig(encodeConfig(config))` | harness `main`: `encodeConfig`'s body, then `decodeConfig`'s on its result | exact |
| the scenario's `JSON.parse(JSON.stringify(…))` between the calls | not encoded | outside the functions under test; on these values (strings, integers, arrays of strings, plain objects) it returns an equal object, and the decoded lists are then equal copies of the original ones rather than the same arrays, which `assert.deepEqual` treats as equal |

## Spec

| conjunct | source |
|---|---|
| `pre`: `schemaVersion` 1; the commit non-empty; the mode among `MODES` and the scope among `SCOPES`; `features` a valid list; each language absent or present with a valid list; at least one language present | Assumes: "the config is well formed: schemaVersion 1, a non-empty code-proof commit, a known mode and scope, and non-empty lists of non-empty strings for the features and for each language it names, with at least one language" |
| `pre`: `minRulesPerFunction` and `budgetMinutesPerRule` at least 1 | Assumes: "minRulesPerFunction and budgetMinutesPerRule are integers of at least 1" |
| `pre`: every slice within `s` | the encoding: a list is a slice of `s` |
| `post`: `d.ok` is 1; every decoded field equals the original; the same languages are present, each with the same slice; `features` is the same slice; `s` is unchanged | rule: "Decoding an encoded config returns the original config" (pattern `round-trip`); `assert.deepEqual(decoded, { ok: true, value: config })` in the scenario |
| checks: the scenario's default config for "typescript, python" pinned to "cfc4616" decodes to itself; so does a config with every language, two globs for java, `enforced` and `exported`; an empty features list, an empty glob, no language, an empty commit, a scope as the mode, a mode as the scope, `minRulesPerFunction` 0, `budgetMinutesPerRule` 0 and `schemaVersion` 2 give `err` | the rule's scenario, and one case per kind of check |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, the specification and the interpreter
checks compiled, and before the first proof attempt:

frozen: d871a3401c8989a0676fcadae29d21dc23252c12b2a13af6aa54faadf26debd9
