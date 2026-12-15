# unprovedExports — breeze lane: no bug found in the encoding

With the scope `exported`, `unprovedExports` reports a domain function exactly when it is
exported and its id is not in the set of proved ids, at most once and in the order the functions
are given; with the scope `tagged` it reports nothing. Rule proved on model (Breeze).

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `lint.ts` goes through `LEDGER.md`, where every entry is
exact; that step is an argument, not a Lean theorem.

## What was checked

- **Property**: the returned list names functions `0 ≤ k < n` in strictly increasing order, and
  function `k` is in it exactly when the scope is `exported`, `k` is exported and no proved id
  equals `k`'s id.
- **Inputs**: any number of functions with any ids (repeats allowed) and any `exported` flags,
  any set of proved ids, either scope.
- **Not checked**: termination (two loops; unproved); each problem's severity, code, message and
  location, which the rule does not concern and the encoding does not model.
- **Native-run check** (`difftest/`, `run.sh`): 602 of 602 inputs agreed with the unchanged
  function run by Node 22: every case with at most 2 functions, ids and proved ids drawn from two
  strings and at most 2 proved ids, under both scopes (294); 300 random cases with up to 6
  functions and 4 proved ids; and 8 outside `pre` (an unknown scope string, an `exported` field
  left undefined). Each case also draws a mode, which the encoding ignores. None failed to run.
  Observable fault class: thrown exceptions.
- **Approximations**: none; the translation is exact (the problem's fields other than which
  function it names are not encoded, as the ledger records).

## Evidence

`Verify.lean`, theorem `unprovedExports_ok`, proved by weakest precondition with procedure
contracts for `has` and `unprovedExports` and one loop invariant each (`Found`: whether the id is
in the prefix of `pr` scanned so far; `Acc`: `out[0..c)` is increasing, below `k`, and lists
exactly the reported functions among the first `k`); `breeze_check.py`:
`PASS unprovedExports_ok (wp proof)`, whose audit admits no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`. The specification was frozen before the first proof attempt
(hash in `LEDGER.md`). Thirteen Lean compiles in all, the checker's and the native-run check's
included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/lint.ts` |
