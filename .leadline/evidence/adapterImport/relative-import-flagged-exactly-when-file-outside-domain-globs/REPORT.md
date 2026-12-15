# adapterImport — breeze lane: no bug found in the encoding

For a TypeScript or Python import whose specifier starts with a dot, `adapterImport` returns a
reason exactly when `inDomain` says no for the file the import names, and that reason is that the
file is outside the domain globs; this holds whatever `inDomain` answers. Rule proved on model
(Breeze).

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `lint.ts` goes through `LEDGER.md`, whose entries are exact
or over-approximations; that step is an argument, not a Lean theorem.

## What was checked

- **Property**: when the specifier's first code unit is `.`, the result is not `undefined`
  exactly when the domain answer is no, and then it is the "outside the domain globs" reason.
- **Inputs**: every language, every first code unit (Java never `.`), every domain answer and
  every I/O answer.
- **Not checked**: which path `inDomain` is asked about (`resolveRelative` plus the extension
  test, `pythonRelative`): the domain answer is an arbitrary input, so the property holds whatever
  path is asked; the I/O answers for non-relative specifiers, which the rule does not concern.
- **Native-run check** (`difftest/`, `run.sh`): 232 of 232 inputs agreed with the unchanged
  function run by Node 22, comparing the result and the number of `inDomain` calls: 220 cases
  pairing each of 44 specifier entries (relative ones such as `./money`, `../adapters/db`, `.`, `..`,
  `../../x/./y.js`, `..adapters.db`; I/O modules and plain modules in each language; the empty
  specifier) with each file of its language and both domain answers, and 12 outside `pre` (a
  Java specifier starting with a dot, a language outside the `switch`). None failed to run.
  Observable fault class: thrown exceptions.
- **Approximations**: `inDomain`'s answer and the I/O checks' answers are arbitrary yes/no inputs
  (over); the path asked about and the importing file are not modelled (over). See `LEDGER.md`.

## Evidence

`Verify.lean`, theorem `adapterImport_ok`, proved by weakest precondition (no loops; one split per
`IF`, then the leaf's return value checked); `breeze_check.py`: `PASS adapterImport_ok (wp
proof)`, whose audit admits no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The
specification was frozen before the first proof attempt (hash in `LEDGER.md`). Eight Lean
compiles in all, the checker's and the native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/lint.ts` |
