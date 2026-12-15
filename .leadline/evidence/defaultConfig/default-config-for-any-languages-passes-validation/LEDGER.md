# config.ts (`defaultConfig`, through `encodeConfig` and `decodeConfig`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| strings | one integer per distinct string: `""` is 0, `MODES` 1 and 2, `SCOPES` 3 and 4, the four literals of `defaultConfig` 5 to 8, any other string at least 9 | exact: strings are only copied, compared with the allowed values, and tested for being empty |
| `languages: readonly Language[]` | the global array `langs[0..nl)`: 1 `typescript`, 2 `java`, 3 `python`, another code for any other string | exact |
| `codeProofCommit` | the parameter `commit` of the procedure `defaultConfig`, a string code | exact |
| numbers (`CONFIG_SCHEMA_VERSION`, `DEFAULT_POLICY.minRulesPerFunction`, `DEFAULT_BUDGET_MINUTES`) | the integer itself, inlined | exact |
| the array literals `['features/**/*.feature']` and the three of `globs` | the one-element slices `s[0..1)`, `s[1..2)`, `s[2..3)`, `s[3..4)` of the global array `s`, stored where the source builds them | exact: no function writes to a list, and each is passed on by reference |
| `globs[language]` and `domain[language] = …` in the `for … of` loop | a `WHILE` over the index; for codes 1 to 3, the flag and the slice of that language; for any other code, nothing | exact for 1 to 3; for any other string the source adds a key holding `undefined`, which the harness's next step, `encodeConfig`, never reads (it reads the keys of `LANGUAGES` only), so the harness's result is the same |
| `domain: Partial<Record<Language, …>>`, `const domain = {}` | one flag per language of `LANGUAGES`: 0 absent, 1 present with its slice; the three flags set to 0 first | exact |
| `DEFAULT_POLICY` | `c.mode := 1` (`advisory`), `c.min := 1`, `c.scope := 3` (`tagged`) | exact: the policy object is only read |
| the `Config` returned | the globals `c.*` | exact |
| `encodeConfig`, `decodeConfig` and the reader | as in the round-trip run's ledger (`encodeConfig--decoding-encoded-config-returns-original-config/LEDGER.md`): the object is the globals `o.*`; `isObject`, `Array.isArray`, `typeof`, `in`, `onlyKeys` and `Number.isInteger` not encoded; `str`, `oneOf`, `integer`, `strArr` return the value read (`strArr`: 1) or -2 with one error; `ne`, `de`, `pe` count the errors; `d.ok` is 1 for `ok`, 0 for `err` | exact on the encoder's output, as there |
| "passes validation" in the rule, and the scenario's `JSON.parse(JSON.stringify(…))` | harness `main`: `defaultConfig(languages, commit)`, then `encodeConfig`'s body on the config and `decodeConfig`'s on the object, without the JSON text between them | exact on these values: the text round trip of strings, integers, arrays of strings and plain objects returns an equal object |

## Spec

| conjunct | source |
|---|---|
| `pre`: `nl` at least 1, and every element of `langs` 1, 2 or 3 | Assumes: "at least one language is given, and each is typescript, java or python" |
| `pre`: `commit` at least 1 | Assumes: "the code-proof commit is a non-empty string" |
| `post`: `d.ok` is 1 | rule: "The default config for any languages passes validation" (pattern `total`); `assert.equal(decoded?.ok, true)` in the scenario |
| checks: the scenario's `defaultConfig(["java"], "cfc4616")` decodes, with java's globs only; "typescript, python", every language and a repeated language decode; no language, an empty commit and only an unknown language give `err`; an unknown language beside a known one is ignored; `post` accepts `d.ok` 1 and rejects 0 | the rule's scenario, and one case per kind of input |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, the specification and the interpreter
checks compiled, and before the first proof attempt:

frozen: 9408038517bc678bfe816c648555967f633f683136e8c3a270c13edd7901d50e
