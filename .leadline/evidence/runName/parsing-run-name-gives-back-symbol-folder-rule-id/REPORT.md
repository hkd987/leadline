# runName — breeze lane: no bug found in the encoding

For every non-empty symbol and every rule id made of lowercase ASCII words joined by single
hyphens, `parseRunName(runName(symbol, ruleId))` gives back `symbolDir(symbol)` and `ruleId`,
whatever the folder name holds (a trailing `-` or a `--` included).

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `paths.ts` goes through `LEDGER.md`, whose rows are all
exact.

## What was checked

- **Property**: after `name = runName(t, r)` and `p = parseRunName(name)`, `p` is defined, its
  `symbolDir` has the units of `symbolDir(t)`, and its `ruleId` has the units of `r`.
- **Inputs**: every non-empty symbol (any sequence of UTF-16 code units) and every rule id
  matching `^[a-z0-9]+(-[a-z0-9]+)*$`, of any length.
- **Not checked**: termination (every loop moves its counter towards its bound; unproved).
- **Native-run check** (`difftest/`, `run.sh`): 55 of 55 inputs agreed with the unchanged
  functions run by Node 22, on the run name and on its parse: 16 boundary symbols (hyphens at
  either end, `--` inside, dots, surrogate pairs and lone surrogates, a slash, the edges of the
  code unit range) with valid rule ids, the scenario, 30 random pairs within `pre`
  (`random.Random(0)`, symbols rich in `-`), and 8 outside it. `post` held on all 47 within
  `pre`. Outside it the assumptions show why they are there: the empty symbol and the empty rule
  id do not parse, and the rule ids `-x` and `a--b` split in the wrong place. None failed to run.
  Observable fault class: thrown exceptions.
- **Approximations**: none; every ledger row is exact.

## Evidence

`Verify.lean`, theorem `runName_ok`, proved by weakest precondition with a contract for
`symbolDir` (the one proved in the run for its own rule; its clause that a non-empty symbol
gives a non-empty folder name is the one used here), two loop invariants for building the run name and one for the search, whose key
step (`only_at`) is that a `--` at or after the separator is the separator itself.
`breeze_check.py`: `PASS runName_ok (wp proof)`, whose audit admits no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`; it takes about 20 seconds. The specification was frozen
before the first proof attempt (hash in `LEDGER.md`). Eight Lean compiles in all, the
native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/paths.ts` |
