/-
Leadline dogfood run: `reader` in `packages/core/src/json.ts` (copied
unchanged as `json.ts`), against the rule "Each read returns a value or
records exactly one error, unless an optional field is absent" (pattern:
total).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.Reader

open LHL LHL.WP LHL.Interp

/-! ## Encoding

`reader(value, at)` returns an object of closures over `value`, `at` and the
array `errors`.  The closures never read `errors`: they only push onto it.  So
one read is modelled from any number `ne` of errors already recorded (by
earlier reads, or `onlyKeys`), and `ne` is the length of `errors` after it.
The text of an error (`here(key)`, `what`) is not modelled.

The read is chosen by `m`: `string` 0, `optionalString` 1, `oneOf` 2,
`integer` 3, `optionalNumber` 4, `object` 5, `optionalObject` 6,
`stringArray` 7.  It reads one field, `value[key]`, given by:

* `fk`, what `key in value` and `typeof` see: -1 when the key is not in the
  object, else the field's JSON kind: `null` 0, boolean 1, number 2, string 3,
  array 4, object 5;
* `v`, the field's value `value[key]`: -1 for `undefined`, else one integer per
  distinct value (identity);
* one flag per test on the value that its kind does not settle, each true
  when it is 1: `nonEmpty` (`v.length > 0`, a string), `isInt`
  (`Number.isInteger(v)`), `isFinite` (`Number.isFinite(v)`), `atLeast`
  (`v >= min`), `strList` (`v.length > 0 && v.every(non-empty string)`, an
  array) and `member` (`allowed.includes(v)`).

`check(key, valid, what) ? a : b` is `checkThen valid a b`: when `valid` is
false, `check` pushes one error (`ne` grows by one); either way it returns
`valid`, on which the ternary branches.  `isObject(v)` is its proved encoding
on the kind.  A read returns into the local `r` (-1 for `undefined`); the
harness `main` stores it in `res`. -/

/-- `check(key, valid, what) ? onValid : onInvalid`. -/
def checkThen (valid : BExpr) (onValid onInvalid : Cmd) : Cmd :=
  IF valid onValid (G "ne" ::= G "ne" + 1 ;; onInvalid)

/-- `isObject(v)`: `typeof v === 'object' && v !== null && !Array.isArray(v)`. -/
def isObjectV : BExpr :=
  (G "fk" ==? 0 ||? G "fk" ==? 4 ||? G "fk" ==? 5) &&? G "fk" !=? 0 &&? !? (G "fk" ==? 4)

/-- `optionalString(key)`. -/
def readOptionalString : Cmd :=
  IF (G "v" ==? -1) ("r" ::= -1)
    (checkThen (G "fk" ==? 3 &&? G "nonEmpty" ==? 1) ("r" ::= G "v") ("r" ::= -1))

/-- `optionalObject(key)`. -/
def readOptionalObject : Cmd :=
  IF (G "v" ==? -1) ("r" ::= -1)
    (checkThen isObjectV ("r" ::= G "v") ("r" ::= -1))

/-- `string(key)`: `check(key, key in value, 'is required') ? optionalString(key) : undefined`. -/
def readString : Cmd :=
  checkThen (G "fk" !=? -1) readOptionalString ("r" ::= -1)

/-- `object(key)`: `check(key, key in value, 'is required') ? optionalObject(key) : undefined`. -/
def readObject : Cmd :=
  checkThen (G "fk" !=? -1) readOptionalObject ("r" ::= -1)

/-- `oneOf(key, allowed)`. -/
def readOneOf : Cmd :=
  checkThen (G "member" ==? 1) ("r" ::= G "v") ("r" ::= -1)

/-- `integer(key, min)`. -/
def readInteger : Cmd :=
  checkThen (G "fk" ==? 2 &&? G "isInt" ==? 1 &&? G "atLeast" ==? 1) ("r" ::= G "v") ("r" ::= -1)

/-- `optionalNumber(key, min)`. -/
def readOptionalNumber : Cmd :=
  IF (G "v" ==? -1) ("r" ::= -1)
    (checkThen (G "fk" ==? 2 &&? G "isFinite" ==? 1 &&? G "atLeast" ==? 1)
      ("r" ::= G "v") ("r" ::= -1))

/-- `stringArray(key)`. -/
def readStringArray : Cmd :=
  checkThen (G "fk" ==? 4 &&? G "strList" ==? 1) ("r" ::= G "v") ("r" ::= -1)

/-- One read, chosen by `m`. -/
def readOne : Cmd :=
  IF (G "m" ==? 0) readString
  (IF (G "m" ==? 1) readOptionalString
  (IF (G "m" ==? 2) readOneOf
  (IF (G "m" ==? 3) readInteger
  (IF (G "m" ==? 4) readOptionalNumber
  (IF (G "m" ==? 5) readObject
  (IF (G "m" ==? 6) readOptionalObject
    readStringArray))))))

def main : Proc where
  params := []
  locals := ["r"]
  body := readOne ;; G "res" ::= V "r"

def prog : Program where
  ints := ["m", "fk", "v", "nonEmpty", "isInt", "isFinite", "atLeast", "strList", "member",
    "ne", "res"]
  arrays := []
  procs := [("main", main)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Each read returns a value or records exactly one error, unless an
optional field is absent".  `Assumes: the object is parsed JSON, so no field
holds undefined`; `Assumes: the field path is any string, and no key names a
property every object inherits, such as toString or __proto__`.

`pre`: the read is one of the eight (`m` 0..7); the field is absent (-1) or
has a JSON kind (0..5); with no inherited key and no field holding
`undefined`, `value[key]` is `undefined` exactly when the key is absent;
`allowed` holds strings only, so only a string can be among them; any number
of errors so far.  The value tests are any flags.

`post`: an optional read (`optionalString`, `optionalNumber`,
`optionalObject`) of an absent field returns `undefined` and records no
error; any other read of an absent field returns `undefined` and records
exactly one error; a read of a present field either returns the field's
value and records no error, or returns `undefined` and records exactly one
error.  All without fault. -/

def spec : Spec where
  pre := fun σ =>
    0 ≤ σ.gv "m" ∧ σ.gv "m" ≤ 7 ∧
    -1 ≤ σ.gv "fk" ∧ σ.gv "fk" ≤ 5 ∧
    (σ.gv "fk" = -1 → σ.gv "v" = -1) ∧ (σ.gv "fk" ≠ -1 → 0 ≤ σ.gv "v") ∧
    (σ.gv "member" = 1 → σ.gv "fk" = 3) ∧
    0 ≤ σ.gv "ne"
  post := fun σ e =>
    ((σ.gv "m" = 1 ∨ σ.gv "m" = 4 ∨ σ.gv "m" = 6) → σ.gv "fk" = -1 →
      e.state.gv "res" = -1 ∧ e.state.gv "ne" = σ.gv "ne") ∧
    ((σ.gv "m" = 0 ∨ σ.gv "m" = 2 ∨ σ.gv "m" = 3 ∨ σ.gv "m" = 5 ∨ σ.gv "m" = 7) →
      σ.gv "fk" = -1 → e.state.gv "res" = -1 ∧ e.state.gv "ne" = σ.gv "ne" + 1) ∧
    (σ.gv "fk" ≠ -1 →
      (e.state.gv "res" = σ.gv "v" ∧ e.state.gv "ne" = σ.gv "ne") ∨
      (e.state.gv "res" = -1 ∧ e.state.gv "ne" = σ.gv "ne" + 1))

/-! ## Checks against the tests

The rule's scenarios on `{"name": "fee", "count": -1}`: `string("name")`
returns "fee" (here 10) with no error; then `integer("count", 0)` on -1 (here
11: an integer, below `min`) returns `undefined` and records one error.  On
`{}`, `optionalString("note")` returns `undefined` and records none.  Also:
`object` of an absent field, `oneOf` in and out of `allowed`, `stringArray`
of a list.  `post` accepts the first scenario's result and rejects a read
that both returns a value and records an error, and an absent optional field
that records one. -/

def inNames : List GVar := ["m", "fk", "v", "nonEmpty", "isInt", "isFinite", "atLeast",
  "strList", "member", "ne"]

/-- `xs` gives `[m, fk, v, nonEmpty, isInt, isFinite, atLeast, strList, member, ne]`. -/
def input (xs : List Int) : State := mkEntry prog (vals (inNames.zip xs)) (arrs [])

/-- `res` and `ne` after running `main`; `none` on a fault. -/
def result (xs : List Int) : Option (Int × Int) :=
  match runMain prog 100 (input xs) [] with
  | .done (.ok e, _) => some (e.state.gv "res", e.state.gv "ne")
  | _ => none

example : result [0, 3, 10, 1, 0, 0, 0, 0, 0, 0] = some (10, 0) := by decide
example : result [3, 2, 11, 0, 1, 1, 0, 0, 0, 0] = some (-1, 1) := by decide
example : result [1, -1, -1, 0, 0, 0, 0, 0, 0, 0] = some (-1, 0) := by decide
example : result [5, -1, -1, 0, 0, 0, 0, 0, 0, 2] = some (-1, 3) := by decide
example : result [2, 3, 12, 1, 0, 0, 0, 0, 1, 0] = some (12, 0) := by decide
example : result [2, 3, 12, 1, 0, 0, 0, 0, 0, 0] = some (-1, 1) := by decide
example : result [7, 4, 13, 0, 0, 0, 0, 1, 0, 0] = some (13, 0) := by decide

def final (xs : List Int) (res ne : Int) : State :=
  ((input xs).updGVar "res" res).updGVar "ne" ne

example : spec.post (input [0, 3, 10, 1, 0, 0, 0, 0, 0, 0])
    (.ok (final [0, 3, 10, 1, 0, 0, 0, 0, 0, 0] 10 0)) := by
  simp only [spec]; decide
example : ¬ spec.post (input [0, 3, 10, 1, 0, 0, 0, 0, 0, 0])
    (.ok (final [0, 3, 10, 1, 0, 0, 0, 0, 0, 0] 10 1)) := by
  simp only [spec]; decide
example : ¬ spec.post (input [1, -1, -1, 0, 0, 0, 0, 0, 0, 0])
    (.ok (final [1, -1, -1, 0, 0, 0, 0, 0, 0, 0] (-1) 1)) := by
  simp only [spec]; decide

/-! ## Proof

`main` has no loop and no call.  Split on every guard (`wp_if`: a branch the
guards taken so far rule out is closed), run the assignments (`wp_steps`),
and close each path's postcondition with `omega` from the guards and `pre`.
-/

theorem reader_ok : Holds spec prog := by
  refine holds_of_specs (specs := ([] : List (PName × Contract)))
    (fun _ _ hs => by first | cases hs | simp [specOf] at hs) ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  simp only [spec] at hpre
  wp_eval at hpre
  obtain ⟨hm0, hm7, hfk0, hfk5, hv1, hv2, hmem, hne⟩ := hpre
  have hv1' := (Classical.em (gv "fk" = -1)).imp_left hv1
  have hv2' := (Classical.em (gv "fk" = -1)).imp_right hv2
  have hmem' := (Classical.em (gv "member" = 1)).imp_left hmem
  clear hv1 hv2 hmem
  simp only [main, readOne, readString, readObject, readOptionalString, readOptionalObject,
    readOneOf, readInteger, readOptionalNumber, readStringArray, checkThen, isObjectV]
  iterate 11
    all_goals (try wp_steps)
    all_goals (try wp_if h)
  all_goals (try wp_steps)
  all_goals (simp only [spec]; wp_eval; omega)

end Leadline.Reader
