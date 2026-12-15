# symbolDir — breeze lane: no bug found in the encoding

For every string, the folder name `symbolDir` returns holds only ASCII letters, digits, dots,
underscores and hyphens, and is no longer than the symbol.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `paths.ts` goes through `LEDGER.md`, whose rows are all
exact.

## What was checked

- **Property**: after `sd = symbolDir(t)`, every code unit of `sd` is in `A-Z`, `a-z`, `0-9`,
  `.`, `_` or `-`, and `0 ≤ sd.length ≤ t.length`.
- **Inputs**: every sequence of UTF-16 code units, of any length: every JavaScript string, lone
  surrogates included.
- **Not checked**: termination (the loop moves `i` forward on every pass; unproved).
- **Native-run check** (`difftest/`, `run.sh`): 88 of 88 inputs agreed with the unchanged
  function run by Node 22: the empty string, every edge of the class and of the surrogate ranges
  alone, surrogate pairs, lone, doubled and misordered surrogates, the scenario's symbol and
  other real symbols, and 40 random strings (`random.Random(0)`). `pre` admits every string, so
  no case lies outside it; `post` held on all 88. None failed to run. Observable fault class:
  thrown exceptions.
- **Approximations**: none; every ledger row is exact.

## Evidence

`Verify.lean`, theorem `symbolDir_ok`, proved by weakest precondition with a contract for
`symbolDir` and one loop invariant: `j ≤ i ≤ n`, every unit of `sd[0..j)` is in the class, and
`sd[0..j)` is `t[0..j)` unchanged or holds an `_` (the contract is shared with the runs for
`evidencePath` and `runName`). `breeze_check.py`: `PASS symbolDir_ok (wp proof)`, whose audit
admits no axiom beyond `propext`, `Classical.choice` and `Quot.sound`; it takes about 8 seconds.
The specification was frozen before the first proof attempt and the hash retaken once after a
form fix that left the encoding and the spec unchanged (`LEDGER.md`). Nine Lean compiles in all,
the native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/paths.ts` |
