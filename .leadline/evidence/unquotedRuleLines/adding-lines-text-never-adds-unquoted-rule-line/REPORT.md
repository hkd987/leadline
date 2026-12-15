# unquotedRuleLines — breeze lane: no bug found in the encoding

For every text, every added lines and every rule, each line that `unquotedRuleLines` leaves
unquoted in `text + '\n' + more` it also leaves unquoted in `text`: adding lines after a line
break never adds an unquoted rule line.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `text.ts` goes through `LEDGER.md`. Its rows are exact but
one: `normalizeRuleText`, `QUOTED_LINE` and the entry built from each line are not encoded, and
each line's entry stands for any kind and any string (over). The rule holds for every such entry,
so it holds whatever the normalization and the prefix match give, as long as a line has the same
entry in both texts.

## What was checked

- **Property**: for `r1 = unquotedRuleLines(text, rule)` and
  `r2 = unquotedRuleLines(text + '\n' + more, rule)`, a candidate line (`Rule: ${rule.text}` or
  `Assumes: ${a}`) kept by the filter for `r2` is kept by the filter for `r1`; both are filters of
  the same candidates in order, so `r2` is a subsequence of `r1` (rule proved on model (Breeze)).
- **Inputs**: every sequence of code units for the text and for the added lines, any rule text and
  any Assumes lines (at least the `Rule:` candidate), and for each line end any entry, the same in
  both calls.
- **Rule change**: a third Assumes line, `String.prototype.normalize follows Unicode NFC, which
  leaves a carriage return ending a line in place`. When `text` ends with a carriage return, its
  last line is `x + '\r'` in `text` and `x` in the longer text (`split(/\r?\n/u)` drops a carriage
  return before a line feed), so the two entries agree only if `normalizeRuleText(x + '\r')` is
  `normalizeRuleText(x)`. The collapse and the trim remove the carriage return once NFC has left
  it at the end, which Unicode NFC does (it is a starter that composes with nothing); the rule
  cannot be proved without saying so, as the `normalizeRuleText` rule says of NFC.
- **Not checked (termination)**: the proof is partial correctness; every loop of the encoding
  moves an index towards a bound.
- **Native-run check** (`difftest/`, `run.sh`): 64 of 64 inputs agreed with the unchanged
  function run by Node 22 (the driver hands the encoding each line's entry, from
  `normalizeRuleText` and `QUOTED_LINE` run for real): the rule's scenario (both steps), the empty
  text and empty added lines, a text ending with CR or CR CR, added lines starting with CR, every
  prefix form, spacing that normalization collapses, NFC that composes, an entry of the wrong
  kind, duplicate Assumes lines, an empty rule text, Unicode line separators, prefixes that do not
  match, and 40 random cases. Four cases add the lines without a line break: two lie outside
  `pre` (the added units join the text's last line; in one of them Node shows the longer text
  leaving unquoted a line the shorter one quotes, which is why the Assumes line about the line
  break is needed), and two add lines that start with their own line feed. None failed to run.
  Observable fault class: thrown exceptions.
- **Approximations**: one over (each line's entry); the rest are exact.

## Evidence

`Verify.lean`, theorem `unquotedRuleLines_ok`, proved by weakest precondition with a contract for
each procedure: `unitAt` returns 10 exactly at a line end of `u[0..len)` (a line feed, or `len`
itself); `matchAt` returns 1 exactly when the entry of the line ending at `e` has candidate `c`'s
kind and text (its loop keeps `eq = 1` exactly while the first `k` units agree); `isQuoted`
returns 0 or 1, and 1 exactly when some line end of `u[0..len)` has candidate `c` as its entry
(its loop keeps `f = 1` exactly when such a line end lies below `i`). `both` keeps, for every
candidate done, `r2[c] = 1 → r1[c] = 1`: every line end of `u[0..n)` is one of `u[0..nu)`, since
`n < nu` and `u[n] = 10`, so a candidate quoted in the shorter text is quoted in the longer.
`breeze_check.py`: `PASS unquotedRuleLines_ok (wp proof)` in 16 seconds, whose audit admits no
axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The specification was frozen before
the first proof attempt (hash in `LEDGER.md`). Eleven Lean runs in all: eight compiles of
`Verify.lean` (one of them of an unchanged file) and three native-run checks (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/text.ts` |
