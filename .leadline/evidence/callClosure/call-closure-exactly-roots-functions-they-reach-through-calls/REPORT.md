# callClosure — breeze lane: no bug found in the encoding, under assumptions

For every list of roots and every map of calls in which each function calls fewer than 100 000
functions and the roots reach at most 16 777 216 functions, `callClosure` returns, sorted and each once, exactly the roots and the functions they
reach through calls: every root, every callee of every function in the result, and nothing that
some set closed under calls and holding the roots leaves out.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `symbols.ts` goes through `LEDGER.md`; two rows are under
(below), the others are exact. The native-run check compares the two on sample inputs.

## What was checked

- **Property**: `out[0..len)` is strictly increasing, holds codes only, holds every root and
  every callee of each of its entries, and lies inside every set that holds the roots and is
  closed under calls: it is the smallest such set, the functions the roots reach.
- **Inputs**: any number of ids, roots (empty and repeated included) and callee lists (empty,
  repeated, self-calls and cycles included); ids that are callees but not keys of the map. Ids
  are codes compared for equality and numbered in sort order (Assumes).
- **Not checked**: termination (partial correctness).
- **Native-run check** (`difftest/`, `run.sh`): 57 of 57 inputs agreed with the unchanged
  function run by Node 22: the rule's scenario, no ids, no roots, a repeated root, ids that are
  not keys, self-calls and repeated callees, a chain, a dense graph, and 40 random inputs within
  pre (`random.Random(0)`). No input of the format lies outside pre. The specification held on
  every input. None failed to run. Observable fault class: thrown exceptions.
- **Approximations**: two rows are under, both V8 limits the encoding does not have.
  `pending.push(...xs)` throws `RangeError` when one function has very many callees (Node 22:
  120 000 pushed, 200 000 threw), and `seen.add` throws `RangeError` past 2^24 = 16 777 216
  members. The result holds for every function calling fewer than 100 000 functions and roots
  reaching at most 16 777 216 functions. The other rows are exact.

## Evidence

`Verify.lean`, theorem `callClosure_ok`, proved by weakest precondition with one loop invariant
for each of the four loops: the copy of the roots onto the stack; the traversal, where every
root, and every callee of a member of `seen`, is in `seen` or on the stack (completeness), every
member of `seen` and of the stack is in every closed set (soundness), and the stack stays within
its `r + e` slots; the pushes of one function's callees; and the output loop, which writes the
members below `k` in order. `breeze_check.py`: `PASS callClosure_ok (wp proof)`, whose audit
admits no axiom beyond `propext`, `Classical.choice` and `Quot.sound`; it takes about 13 seconds.
The specification was frozen before the first proof attempt (hash in `LEDGER.md`). Twelve Lean
compiles in all, the checker's and the native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/symbols.ts` |
