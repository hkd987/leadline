# assess — breeze lane: no bug found in the encoding

For any rules with distinct keys and any entries with distinct keys, `assess` returns without
fault one assessment for each rule and one for each entry that no rule has, and no other: each
rule's key appears exactly once among the assessments' keys, so does each key of an entry without
a rule, and every key that appears is a rule's or an entry's.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `state.ts` goes through `LEDGER.md`, where every entry is
exact; that step is an argument, not a Lean theorem.

## What was checked

- **Property**: for rule keys `rk` and entry keys `ek`, the keys `out[0..m)` assessed satisfy:
  every `k ∈ rk` occurs once; every `k ∈ ek` with `k ∉ rk` occurs once; every key that occurs is
  in `rk` or `ek`.
- **Inputs**: any number of rules and entries, with any keys, as long as no two rules share a
  key and no two entries do (the first Assumes line). Keys are integers ordered as the key
  strings are; `assess` only compares them.
- **Not checked**: each assessment's `state`, `rule`, `entry` and `reasons` (the state is
  `classifyEntry`'s rule, and the reasons `staleReasons`'s); the order of the assessments,
  which the encoding keeps but the rule does not ask for; inputs where keys repeat.
- **Native-run check** (`difftest/`, `run.sh`): 45 of 45 inputs agreed with the unchanged
  function run by Node 22: 8 boundary cases (no rules or entries, rules only, entries only,
  every entry matched, none matched), the rule's scenario, 3 the sort reorders, 30 random ones
  with overlapping keys from 0 to 30, and 3 outside `pre`, where two rules share a key (both are
  assessed, and the entry goes with the first). Inputs where two entries share a key are not run:
  the `Map` collapses them, which the encoding does not model. None failed to run. Observable
  fault class: thrown exceptions.
- **Approximations**: none; the translation is exact. The assessment fields the rule does not
  read are left out, with the argument in `LEDGER.md` that they never change which keys are
  pushed and that computing them cannot throw.

## Evidence

`Verify.lean`, theorem `assess_ok`, proved by weakest precondition with loop invariants:
contracts for `find` (the index of the undeleted entry with a key, or -1) and `sortKeys` (the
scalars kept, and the count of every key among `out[0..m)` unchanged, by an invariant on the
swaps); in `main`, the rule loop keeps `out[0..i) = rk[0..i)` with an entry marked deleted iff
its key is among those rules', and the entry loop keeps `out[0..m) = rk ++ (the unmatched
entries among ek[0..j))`. `breeze_check.py`: `PASS assess_ok (wp proof)`, whose audit admits no
axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The specification was frozen
before the first proof attempt. The proof raises `maxHeartbeats` for `assess_ok` alone, in the
proof region. Sixteen Lean compiles in all, the checker's and the native-run check's included
(budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/state.ts`, `packages/core/src/gherkin.ts` |
