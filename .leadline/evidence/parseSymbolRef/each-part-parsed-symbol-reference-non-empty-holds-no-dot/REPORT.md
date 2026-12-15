# parseSymbolRef — breeze lane: no bug found in the encoding, under assumptions

For every text of at most 536 870 804 code units, when `parseSymbolRef` returns `ok`, its path
has at least one part, and every part is non-empty and holds no `.`, `(` or `)`. The parts are
the text up to its end or its signature's `(`, cut at each `.`. This holds whatever the Unicode
classes `\p{L}` and `\p{N}` of the identifier test answer.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `symbols.ts` goes through `LEDGER.md`; one row is over and
one is under (below), the others are exact. The native-run check compares the two on sample
inputs.

## What was checked

- **Property**: when the result is `ok` (`res = 1`): at least one part; each part
  `t[ps[k]..pe[k])` has `0 ≤ ps[k] < pe[k] ≤ n` and no code unit 46, 40 or 41; the first part
  starts at 0, each next one just after a `.` that ends the one before, and the last ends at the
  end of the text or at a `(`.
- **Inputs**: any text, as UTF-16 code units (Assumes), lone surrogates included; any verdicts
  of the identifier test on non-empty parts.
- **Not checked**: termination (partial correctness); the signature, which the rule does not
  read (its entries may be empty: `f(int,)` gives `int` and an empty string); the error messages.
- **Native-run check** (`difftest/`, `run.sh`): 89 of 89 inputs agreed with the unchanged
  function run by Node 22, comparing `ok` with its parts, `err` because the regex did not match,
  and `err` because a part is not an identifier: the rule's scenario, the empty text, every
  placement of `(` and `)`, empty parts, a part starting with a digit, white space, a line feed,
  an emoji, a lone surrogate, Greek, Japanese and an Arabic digit, and 40 random inputs within
  pre (`random.Random(0)`). The identifier test's verdicts come from the source regex, through
  the oracle in `cases.txt`. No input lies outside pre. The specification held on every input.
  None failed to run. Observable fault class: thrown exceptions.
- **Approximations**: one row is over: the identifier test on a non-empty part may answer
  either way (`HAVOC`), so the result holds for any `\p{L}` and `\p{N}`. One row is under:
  building the error message throws `RangeError` in V8 when the text is within 84 code units of
  the maximum string length (536 870 888), and the encoding returns `err` there; on those texts
  the function throws instead of returning `err`, which breaks nothing the rule says. The other
  rows are exact.

## Evidence

`Verify.lean`, theorem `parseSymbolRef_ok`, proved by weakest precondition with one loop
invariant for each of the four loops (the search for the first parenthesis; the check that the
signature holds none; the split at `.`, whose parts so far are kept in `Split`; the identifier
tests, whose parts so far are non-empty) and two lemmas for the end of `main`: `fin_zero` when
the regex did not match, `fin_one`, which runs the split and the tests, when it did.
`breeze_check.py`: `PASS parseSymbolRef_ok (wp proof)`, whose audit admits no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`; it takes about 9 seconds. The specification was
frozen before the first proof attempt (hash in `LEDGER.md`). Six Lean compiles in all, the
checker's and the native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/symbols.ts` |
