# reader — breeze lane: no bug found in the encoding

On a parsed JSON object, with no key naming an inherited property: an optional read
(`optionalString`, `optionalNumber`, `optionalObject`) of an absent field returns `undefined`
and records no error; every other read of an absent field returns `undefined` and records
exactly one error; and every read of a present field either returns the field's own value and
records no error, or returns `undefined` and records exactly one error. Rule proved on model
(Breeze).

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `json.ts` goes through `LEDGER.md`, where every entry is
exact or over-approximates; that step is an argument, not a Lean theorem.

## What was checked

- **Property**: for each of the eight reads, the number of errors grows by exactly one when the
  read returns `undefined`, and not at all when it returns the field's value, except that an
  optional read of an absent field returns `undefined` with no error; never both a value and an
  error; without fault.
- **Inputs**: every read, after any number of earlier errors, on a field that is absent or holds
  any JSON value, with every outcome of the tests on the value (non-empty, integer, finite, at
  least `min`, a list of non-empty strings, among `allowed`), possible or not.
- **Not checked**: the text of the errors (field path, key, message); `onlyKeys`, which is not a
  read; keys naming inherited properties, which the rule now assumes away (see below).
- **Rule changed**: the drafted Assumes line "the field path and the keys are any strings" made
  the rule false. With the key `toString`, `optionalString` of a field absent from `{}` records
  an error; with `__proto__`, `object` of a field absent from `{}` returns `Object.prototype`
  without one. The line now reads "the field path is any string, and no key names a property
  every object inherits, such as toString or __proto__". The code was not changed.
- **Native-run check** (`difftest/`, `run.sh`): 129 of 129 inputs agreed with the unchanged
  function run by Node 22, on result and error count: every read against an absent field and
  every JSON kind, with every combination of the flags that read tests (numbers include
  `Infinity`, `-Infinity` and `NaN`), some after earlier errors; 30 random cases; and 5 outside
  the precondition (a key holding `undefined`, read by `string`, `object` and `integer`; `oneOf`
  with a number, and with `undefined`, among `allowed`). None failed to run. Observable fault
  class: thrown exceptions.
- **Approximations**: the tests on a value that its kind does not settle are free flags (over:
  the model also admits combinations no value has, such as an integer that is not finite); the
  error list is its length.

## Evidence

`Verify.lean`, theorem `reader_ok`, proved by weakest precondition (no loop, no call: one split
per guard taken); `breeze_check.py`: `PASS reader_ok (wp proof)`, whose audit admits no
axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The specification was frozen before
the first proof attempt (hash in `LEDGER.md`). Four Lean compiles in all, the checker's and the
native-run check's included (budget 25).

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/json.ts` |
