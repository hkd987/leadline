# parseAssumes — breeze lane: no bug found in the encoding

For every description, each string `parseAssumes` returns is not empty, has no white space at
either end, and has no white space inside but single spaces (U+0020, never two side by side).

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `text.ts` goes through `LEDGER.md`. Its rows are exact but
one: the text after the prefix and `normalize('NFC')` are not encoded, and each kept line stands
for whatever string they return (over). The rule holds for every such string, so it holds
whatever NFC does.

## What was checked

- **Property**: for `lines = parseAssumes(description)`, every `line` in `lines` has
  `line.length > 0`, `line.trim() === line`, and every match of `/\s/u` in it is a single `' '`
  (rule proved on model (Breeze)).
- **Inputs**: every sequence of code units, of any length, for the description; for each line the
  code keeps, every sequence of code units for the result of `normalize('NFC')` (an
  over-approximation of what NFC can return).
- **Not checked (termination)**: the proof is partial correctness; every loop of the encoding
  moves an index towards a bound.
- **Native-run check** (`difftest/`, `run.sh`): 68 of 68 inputs agreed with the unchanged
  function run by Node 22, which applies NFC for real (the driver hands the encoding, for each
  kept line, the string NFC returns): the rule's scenario, the empty description, line feeds only,
  CRLF and a lone CR, the prefix in each case and with `ſ` (U+017F), a prefix without its colon or
  not at the start, every kind of white space around and inside a line, characters that are not
  white space (U+0085, U+180E, U+200B), lines left empty, combining marks and Hangul jamo that NFC
  composes, a lone surrogate, the Angstrom sign, a long line, and 40 random strings. No input lies
  outside `pre`, which admits every string. None failed to run. Observable fault class: thrown
  exceptions.
- **Approximations**: one over (the text after the prefix and NFC); the rest are exact.

## Evidence

`Verify.lean`, theorem `parseAssumes_ok`, proved by weakest precondition with a contract for each
procedure: `unitAt`, `lineStart` and `isAssumes` only read `t` within its bounds; `normLine`
keeps `Inv`: the results so far, `out[st[j]..en[j])` for `j < cnt`, are each non-empty and
clean and lie inside `out[0..m)`. Its first loop keeps `tmp[0..j)` collapsed (only spaces or
units that are not white space, no two spaces side by side), the next two leave `tmp[a]` and
`tmp[b - 1]` not white space, and the copy loop writes `out[m..m + b - a)` above every earlier
result, so those stay as they were. `endLine` and `parseAssumes` keep `Inv` and `cnt ≤ i`, so
`st` and `en` (`n + 1` places) are written in bounds. `breeze_check.py`:
`PASS parseAssumes_ok (wp proof)` in 48 seconds, whose audit admits no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`. The specification was frozen before the first proof attempt
(hash in `LEDGER.md`). Fifteen Lean runs in all: ten compiles of `Verify.lean`, two native-run
checks and three small decidability checks (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/text.ts` |
