# resolveRelative — breeze lane: no bug found in the encoding

When the importing file's path holds no `.` or `..` segment, `resolveRelative` returns, for any
specifier, a path none of whose `/`-separated segments is `.` or `..`, and it stays within its
arrays doing so. Rule proved on model (Breeze).

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `lint.ts` goes through `LEDGER.md`, where every entry is
exact; that step is an argument, not a Lean theorem.

## What was checked

- **Property**: the call returns without fault, and no segment of the result is `.` (1) or `..`
  (2).
- **Inputs**: every importing path of at least one segment with no `.` or `..` segment (empty
  segments allowed), and every specifier, as segment lists of any length.
- **Not checked**: termination (two loops; unproved); that the result is the right path (only the
  property above is claimed; the scenario and the native-run check pin down the value).
- **Native-run check** (`difftest/`, `run.sh`): 1388 of 1388 inputs agreed with the unchanged
  function run by Node 22, compared as strings: every importing path of 1 to 3 segments drawn from
  `''` and one name with every specifier of 1 to 3 segments drawn from `''`, `.`, `..` and one name
  (1176); 200 random cases of up to 6 segments each; and 12 outside `pre` (`.` or `..` in the
  importing path). None failed to run. Observable fault class: thrown exceptions.
- **Approximations**: none; the translation is exact.

## Evidence

`Verify.lean`, theorem `resolveRelative_ok`, proved by weakest precondition with one invariant per
loop (`Clean`: no entry of `parts[0..p)` is `.` or `..`, with `p` bounded by the segments read so
far); `breeze_check.py`: `PASS resolveRelative_ok (wp proof)`, whose audit admits no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. The specification was frozen before the first
proof attempt (hash in `LEDGER.md`). Seven Lean compiles in all, the checker's and the native-run
check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/lint.ts` |
