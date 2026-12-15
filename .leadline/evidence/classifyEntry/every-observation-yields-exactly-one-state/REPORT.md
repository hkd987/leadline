# classifyEntry — breeze lane: no bug found in the encoding

For every observation the types allow, `classifyEntry` returns without fault, and what it
returns is one of the eight Leadline states.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `state.ts` goes through `LEDGER.md`, where every entry is
exact; that step is an argument, not a Lean theorem.

## What was checked

- **Property**: the call returns a value, and the value is a state code, `0..7`.
- **Inputs**: every observation: either tag, current hashes present or absent, evidence present
  or absent, any hashes, any re-check result, any recorded result.
- **Not checked**: which state is returned for a given observation (the order of the checks);
  only the scenarios and the native-run check pin that down.
- **Native-run check** (`difftest/`, `run.sh`): 1156 of 1156 inputs agreed with the unchanged
  function run by Node 22: every combination of tags, flags, re-check results and recorded
  results, with each hash drawn from two strings, so every equal and unequal pairing occurs; and 4
  recorded results outside `ProofResult`. None failed to run. Observable fault class: thrown
  exceptions.
- **Approximations**: none; the translation is exact.

## Evidence

`Verify.lean`, theorem `classifyEntry_ok`, proved by weakest precondition (no loops; one split
per `if … return`); `breeze_check.py`: `PASS classifyEntry_ok (wp proof)`, whose audit admits no
axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The specification was frozen before
the first proof attempt (hash in `LEDGER.md`). Seven Lean compiles in all, the checker's and the
native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `9cbd5975`, Lean `v4.35.0` |
| source revision | Leadline `89b507b`, `packages/core/src/state.ts` |
