/-
The native-run check's encoding side for `reader`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.Reader

open LHL LHL.Interp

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

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

def inNames : List GVar := ["m", "fk", "v", "nonEmpty", "isInt", "isFinite", "atLeast",
  "strList", "member", "ne"]

/-- One case: the ten inputs. -/
def runCase (xs : List Int) : String :=
  let gvals : List (GVar × Int) := inNames.zip xs
  let contents : List (GAVar × Array Int) := []
  let σ := (entryState prog gvals contents).toState
  match prog.exec 100 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      s!"{fmt xs} => {e.state.gv "res"} {e.state.gv "ne"} | spec: {sp}"
  | .done (.error _, _) => s!"{fmt xs} => FAULT | spec: no final state"
  | _ => s!"{fmt xs} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.Reader
