# staleReasons — breeze lane: no bug found in the encoding

For any entry hashes and current hashes, `staleReasons` returns without fault exactly one reason
for each hash that changed: the number of reasons is the number of changed hashes, and the
reasons are, in order, the source reason if the source hash changed and the rule reason if the
rule hash changed.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `state.ts` goes through `LEDGER.md`, where every entry is
exact; that step is an argument, not a Lean theorem.

## What was checked

- **Property**: for hashes `es`, `er` (the entry's) and `cs`, `cr` (the current ones), the result
  has `[es ≠ cs] + [er ≠ cr]` reasons, and they are `[1]` if `es ≠ cs`, followed by `[2]` if
  `er ≠ cr` (1: 'the function or a function it calls changed', 2: 'the rule or its Assumes:
  lines changed').
- **Inputs**: any four hashes; equality is the only relation between them that matters (the
  Assumes line), so every case of which hashes changed is covered.
- **Not checked**: the entry's other fields, which the function does not read; the wording of the
  reasons.
- **Native-run check** (`difftest/`, `run.sh`): 34 of 34 inputs agreed with the unchanged
  function run by Node 22: 12 boundary cases (neither, one or both hashes changed; equal values
  across the two kinds), 20 random ones drawn from a small range so that some hashes are equal,
  and 2 with large and negative numbers. `pre` admits every input, so none lies outside it. None
  failed to run. Observable fault class: thrown exceptions.
- **Approximations**: none; the translation is exact.

## Evidence

`Verify.lean`, theorem `staleReasons_ok`, proved by weakest precondition (no loops): a contract
for `staleReasons` giving its count and its reasons, proved over the four paths through its two
conditionals; `breeze_check.py`: `PASS staleReasons_ok (wp proof)`, whose audit admits no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`. The specification was frozen before the
first proof attempt. Twelve Lean compiles in all, the checker's and the native-run check's
included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/state.ts` |
