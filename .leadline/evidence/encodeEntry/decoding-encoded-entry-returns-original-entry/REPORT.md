# encodeEntry — breeze lane: no bug found in the encoding

For every well-formed entry, decoding the object `encodeEntry` returns succeeds and gives back
the original entry: every field has its value, and each optional field, nested ones included,
is absent exactly when it is absent in the original.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `entry.ts` and `json.ts` goes through `LEDGER.md`, where
every row is exact.

## What was checked

- **Property**: after `encodeEntry(entry)` and `decodeEntry` on its result, the result is
  `ok`, and the decoded entry equals `entry` field by field, `counterexample` and `signOff`
  included.
- **Inputs**: every entry the rule's two Assumes admit: `schemaVersion` 1, non-empty strings,
  a known language, pattern, result and lane, any combination of the optional fields
  (`theorem`, `durationSeconds`, `counterexample` with or without `regressionTest`, `signOff`
  with or without `note`), and a duration, when present, that is a finite number of at least 0.
- **A new Assumes**: the rule did not hold as written. `encodeEntry` writes `durationSeconds`
  as given, and `decodeEntry` rejects a negative or non-finite one, so such an entry does not
  survive. The rule now says so: `Assumes: a duration, when present, is a finite number of at
  least 0`.
- **Native-run check** (`difftest/`, `run.sh`): 85 of 85 inputs agreed with the unchanged
  functions run by Node 22: all 54 combinations of the optional fields, the scenarios' entries
  among them, and 31 malformed entries, one bad field each (an empty string, a value outside
  `LANGUAGES`, `PATTERNS`, `RESULTS` or `LANES`, a negative duration, an empty nested string,
  `schemaVersion` 0 or 2). None failed to run. Observable fault class: thrown exceptions.
- **Approximations**: none beyond exact rows; `NaN` and the infinities are outside the domain
  by the new Assumes, and the scenarios' `JSON.parse(JSON.stringify(…))` lies between the two
  functions, outside them (`LEDGER.md`).

## Evidence

`Verify.lean`, theorem `roundTrip_ok`, proved by weakest precondition with a contract for each
reader (`str`, `optStr`, `oneOf`, `optNum`, `optObj`: the globals are unchanged, and a
well-formed value is returned as read). `main` is cut after `encodeEntry`, where the object holds
the entry's fields; `decodeEntry` then runs one field at a time, each reader returning its
field and each error check false. Only the presence of `counterexample` and `signOff` splits
the paths, four in all. `breeze_check.py`: `PASS roundTrip_ok (wp proof)`, whose audit admits
no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The specification was frozen
before the first proof attempt (hash in `LEDGER.md`). Eight Lean compiles in all, the
checker's and the native-run check's included (budget 25); the proof compiles in about 25
seconds.

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `9cbd5975`, Lean `v4.35.0` |
| source revision | Leadline `3ab1817`, `packages/core/src/entry.ts` and `packages/core/src/json.ts` |
