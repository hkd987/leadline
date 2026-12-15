# slugify — breeze lane: no bug found in the encoding

For every input string, the slug `slugify` returns is a valid rule id: it is not empty, has at
most 64 units, is made of `[a-z0-9]` and single hyphens with a letter or digit at each end, and
`isRuleId` returns `true` on it.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `text.ts` goes through `LEDGER.md`. Its rows are exact but
one: the Unicode steps (`normalize('NFKD')`, removing `\p{M}`, `toLowerCase()`) are not encoded,
and the input stands for whatever they return (over). The rule holds for every sequence of code
units after those steps, so it holds whatever they do.

## What was checked

- **Property**: after `slug = slugify(text)`, `slug` matches `^[a-z0-9]+(-[a-z0-9]+)*$` and has at
  most 64 units, and `isRuleId(slug)` is `true` (rule proved on model (Breeze)).
- **Inputs**: every sequence of code units, of any length, for the text after the Unicode steps
  (an over-approximation of what NFKD, the mark removal and `toLowerCase` can return).
- **Not checked (termination)**: the proof is partial correctness; every loop of the encoding
  moves an index towards a bound.
- **Native-run check** (`difftest/`, `run.sh`): 87 of 87 inputs agreed with the unchanged
  functions run by Node 22, which apply the Unicode steps for real (the driver hands the encoding
  the units they return): the rule's two scenarios, the empty string, separators only, stop words
  only, the 64-unit limit on each side, a first word longer than 64 units, accents, a ligature,
  full-width letters, capitals, the Kelvin sign, sharp s, an emoji, lone surrogates, and 40 random
  strings. No input lies outside `pre`, which admits every string. None failed to run. Observable
  fault class: thrown exceptions. `isRuleId`'s encoding is also checked on its own in
  `Verify.lean` against ids it must reject.
- **Approximations**: one over (the Unicode steps); the rest are exact.

## Evidence

`Verify.lean`, theorem `slugify_ok`, proved by weakest precondition with a contract for each
procedure: `copy` and `append` keep `o[0..m)` a valid prefix of a slug (letters, digits and single
hyphens, a letter or digit first and last, at most 64 units); `slugify` keeps that through its
second scan, whose invariant also says the current word is letters and digits; `isRuleId`
returns 1 on any valid id (its automaton's state is 1 exactly after a letter or digit).
`breeze_check.py`: `PASS slugify_ok (wp proof)` in 17 seconds, whose audit admits no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`. The specification was frozen before the
first proof attempt (hash in `LEDGER.md`). Ten Lean compiles in all, the native-run check's
included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/text.ts` |
