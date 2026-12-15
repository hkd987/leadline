# ruleHashInput — breeze lane: no bug found in the encoding

When the pattern, the text and the Assumes lines hold no line break and the symbols hold no line
break and no space, reading the string `ruleHashInput` returns back (split at its line breaks,
strip `pattern: `, `proves: `, `rule: ` and `assumes: `, split the symbols at their spaces) gives
exactly the pattern, `[symbol, ...alsoProves]`, the text and the Assumes lines it was made from,
however many symbols and Assumes lines there are and however long each string is. So two rules
that differ in any of these fields have different hash inputs.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `gherkin.ts` goes through `LEDGER.md`; every entry is exact
but one `over` (the pattern may be any string without a line break, more than the six words of
`Pattern`), which only widens what was proved. That step is an argument, not a Lean theorem.

## What was checked

- **Property**: `decode(out[0..m))` is `(pattern, symbol :: alsoProves, text, assumes)`, where
  `out[0..m)` is the string `main` builds the way `ruleHashInput` does.
- **Inputs**: every pattern, symbol, list `alsoProves`, text and list `assumes` of code-unit
  strings of any length with no 10 (line break) in any of them and no 32 (space) in a symbol. This
  asks less than the Assumes lines: a symbol may be empty or hold a tab.
- **Not checked**: termination (every loop runs a bounded number of times; unproved); inputs with
  a line break in a field or a space in a symbol, which the Assumes lines exclude (they do not read
  back, as the native-run check shows).
- **Native-run check** (`difftest/`, `run.sh`): 47 of 47 inputs agreed with the unchanged function
  run by Node 22 (12 boundary cases, among them the unit test, the scenario's two texts, empty
  strings, prefixes inside the text, tabs, carriage returns, lone surrogates and 0; 30 random rules
  within `pre`; 5 outside it), on both the hash input and its reading; the driver reads back as the
  harness does. Within `pre`, `post` held on all 42. None failed to run. Observable fault class:
  thrown exceptions.
- **Approximations**: one `over` row (the pattern); the rest are exact. The reading is the
  harness's, not the source's, and is the same on both sides of the native-run check.

## Evidence

`Verify.lean`, theorem `ruleHashInput_ok`, proved by weakest precondition: a contract for `app`
(it appends `src[a..b)` or `lit[a..b)` to `out` and returns the new end) proved with a loop
invariant; one lemma per step of `main` (a literal, an input string) that keeps `Mid` (the globals
agree with the entry's except `out`, whose first `w` units are what was written so far); a lemma
per loop with its invariant; and a lemma that `decode` gives back the fields from what `main`
wrote when no field holds the separators. `breeze_check.py`: `PASS ruleHashInput_ok (wp proof)`,
whose audit admits no axiom beyond `propext`, `Classical.choice` and `Quot.sound`; it takes about
19 seconds. Eleven Lean compiles in all (budget 25): nine of `Verify.lean` (the checker's two runs
that compiled included) and two of `difftest/Run.lean`. A first version of the proof that walked
`main` in one piece took 142 seconds and ran out of heartbeats; cut into the step and loop lemmas
above, the whole file compiles in 13 seconds.

The specification was frozen after the encoding, the specification and the interpreter checks
compiled, and before the proof was written. It was refrozen twice afterwards, to get past the
checker, with the claim unchanged: an `instance` that made `NoUnit` decidable became an `abbrev`,
and `strip`, `stripAll` and `decode` lost their catch-all `match` branches (rewritten with
`Option.bind`), which the audit refuses. `LEDGER.md` lists both hashes and the reasons.

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/gherkin.ts` |
