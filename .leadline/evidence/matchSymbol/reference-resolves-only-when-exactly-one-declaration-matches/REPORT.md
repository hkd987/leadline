# matchSymbol — breeze lane: no bug found in the encoding

For every reference and every list of declarations, `matchSymbol` returns `ok` with a
declaration exactly when that declaration is the only one that matches the reference; it
returns `none` exactly when no declaration matches, and `ambiguous` exactly when two or more do.
A declaration matches when its path ends with the reference's path and, if the reference has a
signature, its parameter types are that signature, string for string.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `symbols.ts` goes through `LEDGER.md`, whose rows are all
exact; the native-run check compares the two on sample inputs.

## What was checked

- **Property**: the result is one of three cases: `ok` with a declaration that matches and is
  the only one that does; `none`, and no declaration matches; `ambiguous`, and two different
  declarations match.
- **Inputs**: any number of declarations, each with a path and parameter types of any length,
  and any reference: a path of any length (empty included), with or without a signature. Strings
  are codes compared for equality (Assumes).
- **Not checked**: termination (partial correctness), and the candidate list of an ambiguous
  result, which the rule does not mention.
- **Native-run check** (`difftest/`, `run.sh`): 59 of 59 inputs agreed with the unchanged
  function run by Node 22: the rule's scenario, empty lists and paths, a reference longer than
  every path, empty signatures, three-way matches, the empty string and a string holding a dot as
  path parts, and 40 random inputs within pre (`random.Random(0)`). No input of the format lies
  outside pre. The specification held on every input. None failed to run. Observable fault
  class: thrown exceptions.
- **Approximations**: none; every ledger row is exact.

## Evidence

`Verify.lean`, theorem `matchSymbol_ok`, proved by weakest precondition with a contract for each
of `ends` and `same` (each returns 1 exactly when its declaration's path ends with the
reference's, or its types are the signature) and one loop invariant for each of the three loops:
in `main`, what `cnt` and `first` say about the declarations below `i`. `breeze_check.py`:
`PASS matchSymbol_ok (wp proof)`, whose audit admits no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`; it takes about 9 seconds. The specification was frozen
before the first proof attempt (hash in `LEDGER.md`). Fourteen Lean compiles in all, the
checker's and the native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/symbols.ts` |
