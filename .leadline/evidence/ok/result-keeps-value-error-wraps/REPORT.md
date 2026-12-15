# ok — breeze lane: no bug found in the encoding

For any value, `ok(value)` returns a success whose `value` is that very value and which has no
`error` key; for any error, `err(error)` returns a failure whose `error` is that very error and
which has no `value` key. Rule proved on model (Breeze).

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `result.ts` goes through `LEDGER.md`, where every entry is
exact; that step is an argument, not a Lean theorem.

## What was checked

- **Property**: both calls return without fault; `ok(value)` gives `ok` true, the key `value`
  holding the value passed, and no key `error`; `err(error)` gives `ok` false, the key `error`
  holding the error passed, and no key `value`.
- **Inputs**: any value and any error, each an arbitrary integer standing for a distinct value.
- **Not checked**: that each call returns a new object (no aliasing between results), and
  `readonly`, which TypeScript enforces only at compile time.
- **Native-run check** (`difftest/`, `run.sh`): 354 of 354 inputs agreed with the unchanged
  functions run by Node 22: every pair from 18 values (`undefined`, `null`, `0`, `-0`, `1`, `-1`,
  `1.5`, `NaN`, `Infinity`, `''`, `'text'`, `true`, `false`, `{}`, `[]`, `{ a: 1 }`, a function, a
  symbol), compared by identity (`Object.is`), and 30 random pairs of fresh objects. None failed
  to run. The precondition admits every input, so no case lies outside it. Observable fault class:
  thrown exceptions.
- **Approximations**: none; the translation is exact.

## Evidence

`Verify.lean`, theorem `ok_ok`, proved by weakest precondition (straight-line, no procedure
contracts); `breeze_check.py`: `PASS ok_ok (wp proof)`, whose audit admits no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. The specification was frozen before the first
proof attempt (hash in `LEDGER.md`). Six Lean compiles in all, the checker's and the native-run
check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/result.ts` |
