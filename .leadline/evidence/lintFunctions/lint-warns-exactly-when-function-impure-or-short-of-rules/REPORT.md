# lintFunctions — breeze lane: no bug found in the encoding

For every name a rule mentions, `lintFunctions` warns nothing when no facts resolved for it, and
otherwise warns exactly when the function is async, has a nondeterministic read, has an import
that `adapterImport` flags, or fewer rules name it than `minRulesPerFunction`, whatever
`adapterImport` answers for each import. Rule proved on model (Breeze).

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `lint.ts` goes through `LEDGER.md`; that step is an
argument, not a Lean theorem.

## What was checked

- **Property**: for each `rs[r]` and each `alsoProves` entry `s`: if no key of `functions` is
  `s`, no warning names `s`; if the key at position `i` is `s`, a warning names `s` exactly when
  `isAsync[i]`, `nondeterminism` is non-empty, some import's `adapterImport` answer is a reason,
  or the number of rules naming `s` (`rulesNaming`) is below `min`.
- **Inputs**: any rules with any symbols and `alsoProves` lists (repeats allowed), any map of
  facts with any number of nondeterministic reads and imports, any adapter answer per import, any
  `min`.
- **Not checked**: termination (five loops; unproved); the codes, messages, locations and order
  of the warnings, which the rule does not concern and the encoding does not model (it counts the
  warnings per name).
- **Native-run check** (`difftest/`, `run.sh`): 1768 of 1768 inputs agreed with the unchanged
  function run by Node 22, compared as the number of warnings per name: 1462 boundary cases (min
  1 or 2; up to two rules naming 1 or 2 with `alsoProves` empty, `[1]` or `[3]`; no functions or
  one, named 1 or 3, pure, async, with one or two reads, or with imports flagged and not); 300
  random cases with up to 4 rules and 4 functions and `min` from -1 to 4; and 6 outside `pre`
  (`isAsync` left undefined). The driver gives each import a real specifier (`node:fs`,
  `./out/x`, `lodash`, `./in/x`) that `adapterImport` flags or not as the case says. None failed
  to run. Observable fault class: thrown exceptions.
- **Approximations** (ledger, over): the order of the names is any order, where the code sorts
  them; `adapterImport`'s answer for each import is any yes or no, so the language, file,
  specifiers and `inDomain` are not modelled. Both widen what the proof covers; every other entry
  is exact, `minRulesPerFunction` included (a count below any number is a count below an integer).

## Evidence

`Verify.lean`, theorem `lintFunctions_ok`, proved by weakest precondition with procedure
contracts for `lookup`, `includes`, `ruleCount`, `adapters` and `lintFunctions`, one loop
invariant each (`Look`: the position of the key among those scanned; `Has`: whether the name is in
the scanned part of `alsoProves`; `rulesNaming`: the count over the rules scanned; `Pos`: the
count of flagged imports is positive exactly when one is flagged; `invL`: names `0..q` are done),
and two cut points in the loop body (`MidA` after the async check, `MidL` before the store). The
uniqueness of the map's keys and of `symbols` turns the per-position result into the rule's
"exactly when" (`checked_all`). `breeze_check.py`: `PASS lintFunctions_ok (wp proof)` in 11.4 s,
whose audit admits no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The
specification was frozen before the first proof attempt (hash in `LEDGER.md`). Fifteen Lean
compiles in all, the checker's and the native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/lint.ts` |
