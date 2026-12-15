# verdictFor — breeze lane: no bug found in the encoding

For each of the eight Leadline states and either value of `signedOff`, `verdictFor` in enforced
mode never returns a lighter verdict than in advisory mode: both are verdicts, and
`0 ≤ advisory ≤ enforced ≤ 2`.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `state.ts` goes through `LEDGER.md`, where every entry is
exact; that step is an argument, not a Lean theorem.

## What was checked

- **Property**: for a state `s` in `0..7` and `signedOff` `so` in `{0, 1}`,
  `a = verdictFor(s, 'advisory', so)` and `b = verdictFor(s, 'enforced', so)` satisfy
  `0 ≤ a ≤ b ≤ 2`.
- **Inputs**: every state and both values of `signedOff`.
- **Not checked**: strings outside `STATES`, which the `State` type excludes (the function then
  returns `undefined`, which the encoding returns as -1); whether the verdict for each state is
  the right one, beyond the order between the modes.
- **Native-run check** (`difftest/`, `run.sh`): 30 of 30 inputs agreed with the unchanged
  function run by Node 22: all 16 inputs of `pre`, 8 random ones (states in `-2..9`, `signedOff`
  in `-1..2`) and 6 outside `pre` (no such state, or a `signedOff` other than 0 or 1). None failed
  to run. Observable fault class: thrown exceptions.
- **Approximations**: none; the translation is exact.

## Evidence

`Verify.lean`, theorem `verdictFor_ok`, proved by weakest precondition (no loops): a contract for
`verdictFor` that gives its result for each group of cases, then `omega` over the two calls;
`breeze_check.py`: `PASS verdictFor_ok (wp proof)`, whose audit admits no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. The specification was frozen before the first
proof attempt. Five Lean compiles in all, the checker's and the native-run check's included
(budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/state.ts` |
