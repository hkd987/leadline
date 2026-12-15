# defaultConfig — breeze lane: no bug found in the encoding

For every non-empty list of languages, each typescript, java or python, and every non-empty
code-proof commit, the config `defaultConfig` returns passes validation: `decodeConfig` on the
object `encodeConfig` writes for it returns `ok`.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `config.ts` and `json.ts` goes through `LEDGER.md`, where
every row is exact.

## What was checked

- **Property**: `decodeConfig(encodeConfig(defaultConfig(languages, commit)))` is `ok`.
- **Inputs**: every list of languages the rule's first Assumes admits (any length from 1, any
  order, repeats allowed) and every non-empty commit (the second Assumes).
- **No change to the rule**: it holds as written; both Assumes are needed, since an empty list
  gives a config with no language and an empty commit gives an empty `codeProof.commit`, and
  `decodeConfig` rejects both.
- **Native-run check** (`difftest/`, `run.sh`): 91 of 91 inputs agreed with the unchanged
  functions run by Node: every non-empty list of distinct languages in every order (15),
  repeated languages and lists of 10 and 12 (5), ten commits (among them the mode, scope and
  glob strings and a long one), 11 cases outside the Assumes (no language, an empty commit,
  only languages outside `LANGUAGES`, a language outside `LANGUAGES` beside a known one), and 50
  seeded random cases. 70 decoded without errors, 21 gave `err`; none failed to run. Observable
  fault class: thrown exceptions.
- **Approximations**: none beyond exact rows; a language outside `LANGUAGES` (outside the type
  and the Assumes) adds a key holding `undefined` that the model leaves out, which `encodeConfig`
  never reads (`LEDGER.md`).

## Evidence

`Verify.lean`, theorem `defaultConfig_ok`, proved by weakest precondition. `defaultConfig` has a
contract: on the rule's inputs it writes a well-formed config, by a loop invariant (`langs`, `nl`
and the commit unchanged, the glob lists in place, each language absent or present with its
globs, and one present once a language has been read); each pass of the loop splits three ways,
on the language read. `main` is cut after that call; the rest is the round-trip run's proof of
`encodeConfig` and `decodeConfig` (each reader's contract, `strArr` by its own loop invariant,
cuts after `encodeConfig` and after each language of `decodeDomain`, and the remaining fields
one at a time). `breeze_check.py`: `PASS defaultConfig_ok (wp proof)`, whose audit admits no
axiom beyond `propext`, `Classical.choice` and `Quot.sound`; it takes about 16 seconds. The
specification was frozen before the first proof attempt (hash in `LEDGER.md`). Thirteen Lean
compiles in all, the checker's and the native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/config.ts` and `packages/core/src/json.ts` |
