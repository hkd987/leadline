# summarize — breeze lane: no bug found in the encoding

When every element is one of the eight Leadline states, the eight counts that `summarize`
returns add up to `total`, and `total` is the number of states given.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `state.ts` goes through `LEDGER.md`, where every entry is
exact (one under `pre`); that step is an argument, not a Lean theorem.

## What was checked

- **Property**: `proved + stale + missing + refuted + inconclusive + recheck-failed + orphaned +
  unresolved = total` and `total = states.length`.
- **Inputs**: every list of the eight states, of any length, the empty list included.
- **Not checked**: termination (the loop runs `states.length` times; unproved); strings outside
  `STATES`, which the type excludes; that each count is the number of its own state (only their
  sum is claimed).
- **Native-run check** (`difftest/`, `run.sh`): 40 of 40 inputs agreed with the unchanged function
  run by Node 22 (7 boundary cases, 30 random lists within `pre`, 3 with codes outside `STATES`,
  passed to Node as unknown strings); none failed to run. Observable fault class: thrown exceptions.
- **Approximations**: none; the translation is exact under `pre`.

## Evidence

`Verify.lean`, theorem `summarize_ok`, proved by weakest precondition with a loop invariant (the
eight counters sum to the number of states read); `breeze_check.py`: `PASS summarize_ok (wp
proof)`, whose audit admits no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The
specification was frozen before the first proof attempt (hash in `LEDGER.md`). Nine Lean compiles
in all, the checker's and the native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `9cbd5975`, Lean `v4.35.0` |
| source revision | Leadline `89b507b`, `packages/core/src/state.ts` |
