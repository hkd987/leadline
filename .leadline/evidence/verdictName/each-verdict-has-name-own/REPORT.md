# verdictName — breeze lane: no bug found in the encoding

For every verdict 0, 1 and 2, `verdictName` returns without fault the name of its own: 0 is
`'pass'`, 1 `'warn'` and 2 `'fail'`, so no two verdicts share a name.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `state.ts` goes through `LEDGER.md`, where every entry is
exact; that step is an argument, not a Lean theorem.

## What was checked

- **Property**: for any two verdicts `x` and `y` in `0..2`, each call returns the name matching
  its verdict, and `x ≠ y` gives different names.
- **Inputs**: every pair of verdicts.
- **Not checked**: values outside `0..2`, which the `Verdict` type excludes (the code names them
  `'fail'`, and so does the encoding).
- **Native-run check** (`difftest/`, `run.sh`): 15 of 15 inputs agreed with the unchanged
  function run by Node 22: the 9 pairs of verdicts and 6 pairs with a value outside `0..2`. None
  failed to run. Observable fault class: thrown exceptions.
- **Approximations**: none; the translation is exact.

## Evidence

`Verify.lean`, theorem `verdictName_ok`, proved by weakest precondition (no loops; one split per
branch of the conditional); `breeze_check.py`: `PASS verdictName_ok (wp proof)`, whose audit
admits no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The specification was frozen
before the first proof attempt; it was frozen again, unchanged in meaning, when the checker
refused a `Decidable` instance in the frozen region (both hashes and the reason in `LEDGER.md`).
Six Lean compiles in all, the checker's and the native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/state.ts` |
