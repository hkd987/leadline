# isObject — breeze lane: no bug found in the encoding

For every JSON value, `isObject` returns without fault a boolean, and it is `true` exactly when
the value is an object: `null`, booleans, numbers, strings and arrays all give `false`. Rule
proved on model (Breeze).

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `json.ts` goes through `LEDGER.md`, where every entry is
exact; that step is an argument, not a Lean theorem.

## What was checked

- **Property**: the call returns 0 or 1, and 1 exactly when the value's kind is object.
- **Inputs**: every JSON value, by kind: `null`, boolean, number, string, array, object.
- **Not checked**: values that are not JSON (the rule assumes JSON); the native-run check
  samples four of them.
- **Native-run check** (`difftest/`, `run.sh`): 82 of 82 inputs agreed with the unchanged
  function run by Node 22: eight values of each JSON kind (arrays and objects from `JSON.parse`,
  among them `{"__proto__":{}}`, `{"length":0}` and `{"0":"x"}`), 30 random ones, and 4 values
  outside the precondition (`undefined`, a function, a symbol, a bigint). None failed to run.
  Observable fault class: thrown exceptions.
- **Approximations**: none; the translation is exact.

## Evidence

`Verify.lean`, theorem `isObject_ok`, proved by weakest precondition (one `IF`, both branches
return); `breeze_check.py`: `PASS isObject_ok (wp proof)`, whose audit admits no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. The specification was frozen before the first
proof attempt (hash in `LEDGER.md`). Five Lean compiles in all, the checker's and the native-run
check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/json.ts` |
