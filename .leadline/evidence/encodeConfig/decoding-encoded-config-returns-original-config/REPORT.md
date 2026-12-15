# encodeConfig — breeze lane: no bug found in the encoding

For every well-formed config, decoding the object `encodeConfig` returns succeeds and gives back
the original config: every field has its value, the same languages are present, and every list
is the original one.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `config.ts` and `json.ts` goes through `LEDGER.md`, where
every row is exact.

## What was checked

- **Property**: after `encodeConfig(config)` and `decodeConfig` on its result, the result is
  `ok`, and the decoded config equals `config` field by field: `schemaVersion`, `features`,
  each language of `domain` (present exactly when it is present in `config`, with the same
  globs), the commit, the mode, `minRulesPerFunction`, the scope and `budgetMinutesPerRule`.
- **Inputs**: every config the rule's two Assumes admit: `schemaVersion` 1, a non-empty commit,
  a mode among `MODES` and a scope among `SCOPES`, a non-empty list of non-empty strings for
  `features` and for each language present, any non-empty set of languages, and integers of at
  least 1 for `minRulesPerFunction` and `budgetMinutesPerRule`. Lists of any length, shared or
  overlapping, are covered: a list is any slice of one array of strings.
- **No change to the rule**: it holds as written; its Assumes are exactly what the decoder
  checks beyond the types (non-empty strings and lists, at least one language, integers of at
  least 1).
- **Native-run check** (`difftest/`, `run.sh`): 152 of 152 inputs agreed with the unchanged
  functions run by Node: the scenario's config, every non-empty set of languages with every mode
  and scope (28), 8 boundary configs (long, shared and overlapping lists, the mode and scope
  words used as other strings, an absent language whose slice holds an empty string, large
  numbers), 35 malformed configs (one or more bad fields each: `schemaVersion` 0, 2, 3 or -1, an
  empty or reversed list, an empty string first, last or in the middle of a list, no language,
  an empty commit, a mode or scope outside its list, `minRulesPerFunction` or
  `budgetMinutesPerRule` below 1), and 80 seeded random configs, half of them well formed.
  77 decoded to the original config, 75 gave `err`; none failed to run. Observable fault class:
  thrown exceptions.
- **Approximations**: none beyond exact rows; the scenario's `JSON.parse(JSON.stringify(…))`
  lies between the two functions, outside them (`LEDGER.md`).

## Evidence

`Verify.lean`, theorem `encodeConfig_ok`, proved by weakest precondition with a contract for each
reader (`str`, `oneOf`, `integer`: the globals are unchanged, and a valid value is returned as
read; `strArr`: the globals are unchanged, and a valid list gives 1, by a loop invariant: while
every string of `s[lo..i)` is non-empty, `bad` is 0). `main` is cut after `encodeConfig`, where
the object holds the config's fields, and after each language of `decodeDomain` (no error so
far, and the languages decoded so far), so the three languages add two paths each instead of
eight in all; the rest of `decodeConfig` runs one field at a time, each reader returning its
field and each error check false. `breeze_check.py`: `PASS encodeConfig_ok (wp proof)`, whose
audit admits no axiom beyond `propext`, `Classical.choice` and `Quot.sound`; it takes about 15
seconds. The specification was frozen before the first proof attempt (hash in `LEDGER.md`).
Nineteen Lean compiles in all, the checker's and the native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/config.ts` and `packages/core/src/json.ts` |
