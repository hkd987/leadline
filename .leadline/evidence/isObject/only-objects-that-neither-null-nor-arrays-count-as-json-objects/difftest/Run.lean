/-
The native-run check's encoding side for `isObject`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.IsObject

open LHL LHL.Interp

/-! ## Encoding

A JSON value is one of six kinds, and `isObject` reads nothing but its kind,
so the argument is the kind: `null` 0, a boolean 1, a number 2, a string 3,
an array 4, an object 5.  Each test of the `&&` chain is a test on the kind:

* `typeof value === 'object'`: `typeof` gives `'object'` for `null`, an array
  and an object (kinds 0, 4, 5), and `'boolean'`, `'number'` or `'string'`
  for the others;
* `value !== null`: the kind is not 0;
* `!Array.isArray(value)`: the kind is not 4.

None of the tests can fault, so `&&` short-circuiting changes nothing.  The
returned boolean is 1 for `true` and 0 for `false`; the harness `main` stores
it in `res`. -/

def isObject : Proc where
  params := ["kind"]
  locals := []
  body :=
    IF ((V "kind" ==? 0 ||? V "kind" ==? 4 ||? V "kind" ==? 5) &&? V "kind" !=? 0 &&?
        !? (V "kind" ==? 4))
      (RETURN 1)
      (RETURN 0)

def main : Proc where
  params := []
  locals := ["r"]
  body :=
    "r" ::= CALL "isObject" [G "kind"] ;;
    G "res" ::= V "r"

def prog : Program where
  ints := ["kind", "res"]
  arrays := []
  procs := [("main", main), ("isObject", isObject)]
  main := "main"

/-! ## Specification

Rule: "Only objects that are neither null nor arrays count as JSON objects".
`Assumes: the value is any JSON value`.

`pre`: the value is a JSON value, of one of the six kinds `0..5`.  `post`:
`isObject` returns, without fault, a boolean, and it is `true` exactly when
the value is an object (kind 5): `null`, booleans, numbers, strings and arrays
all give `false`. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "kind" ∧ σ.gv "kind" ≤ 5
  post := fun σ e =>
    (e.state.gv "res" = 0 ∨ e.state.gv "res" = 1) ∧
    (e.state.gv "res" = 1 → σ.gv "kind" = 5) ∧
    (σ.gv "kind" = 5 → e.state.gv "res" = 1)

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-- One case: `kind n`; the encoding reads only `kind` (`n` picks the native value). -/
def runCase (xs : List Int) : String :=
  let gvals : List (GVar × Int) := [("kind", xs.headD 0)]
  let contents : List (GAVar × Array Int) := []
  let σ := (entryState prog gvals contents).toState
  match prog.exec 100 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      s!"{fmt xs} => {e.state.gv "res"} | spec: {sp}"
  | .done (.error _, _) => s!"{fmt xs} => FAULT | spec: no final state"
  | _ => s!"{fmt xs} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.IsObject
