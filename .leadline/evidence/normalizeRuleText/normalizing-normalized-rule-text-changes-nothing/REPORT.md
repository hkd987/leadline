# normalizeRuleText — breeze lane: no bug found in the encoding, under assumptions

For every input string, normalizing the result of `normalizeRuleText` again returns the same
string: the second result has the same length and the same code units as the first.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `text.ts` goes through `LEDGER.md`. One entry there is
divergent: Unicode NFC is not encoded, and the second call's normalization is taken to be the
identity. The ledger gives the argument for that, backed by an exhaustive check of the Unicode
data; the argument is not a Lean theorem, so the result is qualified.

## What was checked

- **Property**: after `u = normalizeRuleText(x)` and `w = normalizeRuleText(u)`, `w` has the
  length of `u` and the same code unit at every position.
- **Inputs**: every sequence of code units for the NFC form of `x`, of any length (an
  over-approximation of NFC strings).
- **Retained assumptions**: `normalize('NFC')` is not encoded. For the first call the input
  stands for the normalized text; for the second it is the identity, which holds because the
  first call's result is in NFC (`LEDGER.md`, argument in four steps).
- **Unicode check** (`difftest/nfc-inert.ts`): on Node 22 with Unicode 17.0, every
  white-space character that can occur in NFC text is inert under NFC against every code point,
  has no canonical decomposition, and is produced by no other character's decomposition;
  U+2000 and U+2001 never survive NFC.
- **Native-run check** (`difftest/`, `run.sh`): 125 of 125 inputs agreed with the unchanged
  function run by Node 22, which calls `normalize('NFC')` for real: the scenario's text, every
  white-space unit alone, in runs and mixed, the near misses listed in `LEDGER.md`, accents,
  combining marks, an emoji, and the empty string. Every input is in NFC (the driver reports any
  that is not). None failed to run. Observable fault class: thrown exceptions.
- **Approximations**: one over (the first normalization) and one divergent row with its
  argument (the second); the rest are exact.

## Evidence

`Verify.lean`, theorem `normalizeRuleText_ok`, proved by weakest precondition with a contract
for each call: the first call returns text that is collapsed and has no white space at either
end; on such text the second call copies its input. Four loop invariants per call.
`breeze_check.py`: `PASS normalizeRuleText_ok (wp proof)`, whose audit admits no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. The specification was frozen before the first
proof attempt (hash in `LEDGER.md`). Eight Lean compiles in all, the checker's and the
native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| NFC argument | `LEDGER.md`, with `difftest/nfc-inert.ts` (Unicode 17.0) |
| Lean statement and proof | `breeze_check.py` at code-proof `9cbd5975`, Lean `v4.35.0` |
| source revision | Leadline `df0166f`, `packages/core/src/text.ts` |
