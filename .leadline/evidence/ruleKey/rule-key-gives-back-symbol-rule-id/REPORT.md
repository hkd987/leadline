# ruleKey — breeze lane: no bug found in the encoding

When the rule id holds no `#`, splitting the key `ruleKey` returns at its last `#` gives back
exactly the symbol and the rule id it was made from, whatever the symbol holds (a `#`
included) and however long either part is. So two different (symbol, rule id) pairs never
share a key.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `gherkin.ts` goes through `LEDGER.md`, where every entry is
exact; that step is an argument, not a Lean theorem.

## What was checked

- **Property**: for symbol `s` and rule id `r`, the key `k` has the units of `s`, then `#`,
  then those of `r`, and the split of `k` at its last `#` is `(s, r)`.
- **Inputs**: every pair of code-unit sequences of any length whose rule id holds no 35 (`#`).
- **Not checked**: termination (both loops run a bounded number of times; unproved); rule ids
  holding `#`, which the Assumes line excludes (their key splits elsewhere, as the native-run
  check shows).
- **Native-run check** (`difftest/`, `run.sh`): 46 of 46 inputs agreed with the unchanged
  function run by Node 22 (12 boundary cases, among them the scenario, the unit test, empty
  parts, a symbol holding `#` and lone surrogates; 30 random pairs within `pre`; 4 outside it,
  with `#` in the rule id); the driver splits at the last `#` as the harness does. None failed
  to run. Observable fault class: thrown exceptions.
- **Approximations**: none; the translation is exact. The split is the harness's, not the
  source's, and is the same on both sides of the native-run check.

## Evidence

`Verify.lean`, theorem `ruleKey_ok`, proved by weakest precondition: a contract for `ruleKey`
whose two copy loops keep `Put` invariants (the key holds the symbol at offset 0 and the rule id
at offset `ns + 1`), a lemma that these make the key `s ++ [35] ++ r`, and a lemma that
`splitKey` gives back `(s, r)` when `r` holds no 35. `breeze_check.py`:
`PASS ruleKey_ok (wp proof)`, whose audit admits no axiom beyond `propext`, `Classical.choice`
and `Quot.sound`; it takes about 10 seconds. Twelve Lean compiles in all (budget 25): nine of
`Verify.lean` (the checker's run included) and three of `difftest/Run.lean`.

The specification was frozen after the encoding, the specification and the interpreter checks
compiled, and before the proof was written; it did not change afterwards.

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/gherkin.ts` |
