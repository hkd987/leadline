# evidencePath — breeze lane: no bug found in the encoding

For every symbol other than `..` and every rule id made of lowercase ASCII words joined by single
hyphens, `evidencePath` returns `.leadline/evidence/`, then a folder name of ASCII letters,
digits, dots, underscores and hyphens that is not `..`, then `/`, then the rule id: a path inside
the evidence folder that ends with the rule id.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `paths.ts` goes through `LEDGER.md`, whose rows are all
exact.

The rule first assumed that the symbol and the rule id are any strings. It is false then: the
symbol `..` gives `.leadline/evidence/../x`, which names `.leadline/x`, and a rule id such as
`../../x` climbs out as well. The run proves the rule under two `Assumes:` lines instead: the
symbol is not `..` (the parser accepts `@proves:..`, so this is a real restriction), and the
rule id has the shape `isRuleId` checks.

## What was checked

- **Property**: after `p = evidencePath(t, r)`, `p` starts with `.leadline/evidence/`; the units
  up to the next `/` are in `[A-Za-z0-9._-]` and are not `..`; the units after it are `r`,
  none of them `/` or `.`; so no segment after `.leadline/evidence` is `..` or holds a `/`.
- **Inputs**: every symbol (any sequence of UTF-16 code units) other than `..`, and every rule id
  matching `^[a-z0-9]+(-[a-z0-9]+)*$`, of any length.
- **Not checked**: termination (every loop moves its counter forward; unproved).
- **Native-run check** (`difftest/`, `run.sh`): 56 of 56 inputs agreed with the unchanged
  function run by Node 22: 15 boundary symbols (empty, `.`, `...`, a slash, surrogate pairs and
  lone surrogates, the edges of the code unit range) with valid rule ids, the scenario, 30
  random pairs within `pre` (`random.Random(0)`), and 10 outside it (the symbol `..`; rule ids
  that are empty, upper case, have a leading, trailing or doubled hyphen, a `/`, a `.`, or are
  `..`). `post` held on all 46 within `pre`. None failed to run. Observable fault class: thrown
  exceptions.
- **Approximations**: none; every ledger row is exact.

## Evidence

`Verify.lean`, theorem `evidencePath_ok`, proved by weakest precondition with a contract for
`symbolDir` (its loop invariant as in the run for its own rule, adding that `sd[0..j)` is the
symbol unchanged or holds an `_`, which rules out the folder name `..`) and two loop
invariants for the copies into `p`. `breeze_check.py`: `PASS evidencePath_ok (wp proof)`, whose
audit admits no axiom beyond `propext`, `Classical.choice` and `Quot.sound`; it takes about 27
seconds. The specification was frozen before the first proof attempt (hash in `LEDGER.md`).
Seven Lean compiles in all, the native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/paths.ts` |
