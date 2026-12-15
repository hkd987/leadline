# evaluatePolicy — breeze lane: no bug found in the encoding

When every verdict is 0 (pass), 1 (warn) or 2 (fail), adding one verdict to the list never
improves what `evaluatePolicy` returns: the result after the addition is at least the result
before it, and both are verdicts. In particular a failing check (2) stays failing.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `state.ts` goes through `LEDGER.md`, where every entry is
exact; that step is an argument, not a Lean theorem.

## What was checked

- **Property**: for the first `n` verdicts and the same list with one more verdict added,
  `0 ≤ evaluatePolicy(first n) ≤ evaluatePolicy(all n + 1) ≤ 2`.
- **Inputs**: every list of verdicts in `0..2`, of any length (the first call may be on the
  empty list), and any added verdict in `0..2`.
- **Not checked**: termination (the loop runs `n` times; unproved); values outside `0..2`,
  which the `Verdict` type excludes; the result being the maximum (only the order above is
  claimed).
- **Native-run check** (`difftest/`, `run.sh`): 43 of 43 inputs agreed with the unchanged
  function run by Node 22 (10 boundary cases, 30 random lists within `pre`, 3 outside it);
  none failed to run. Observable fault class: thrown exceptions.
- **Approximations**: none; the translation is exact.

## Evidence

`Verify.lean`, theorem `evaluatePolicy_ok`, proved by weakest precondition with a loop invariant
(`IsWorst`: the running value bounds the prefix and is its least upper bound in `0..`);
`breeze_check.py`: `PASS evaluatePolicy_ok (wp proof)`, whose audit admits no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. Eight Lean compiles in all (budget 25).

The freeze came late: this was Leadline's bootstrapping spike, run by hand, and the hash in
`LEDGER.md` was taken after the proof attempts began. The specification text did not change
during the attempts; the next run of this rule should freeze before its first attempt.

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `9cbd5975`, Lean `v4.35.0` |
| source revision | Leadline `f2c304d`, `packages/core/src/state.ts` |
