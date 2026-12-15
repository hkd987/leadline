/-
The native-run check's encoding side for `ok` and `err`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.ResultWrap

open LHL LHL.Interp

/-! ## Encoding

`ok(value)` and `err(error)` each build and return a fresh object literal.
Each argument is any value; neither function inspects it, it only stores the
reference, so a value is one integer per distinct value (identity), and
`value` and `error` are those integers.

The object `ok(value)` returns is the globals `a.*`, the one `err(error)`
returns the globals `b.*`.  An object field is its value: the `ok` field is 1
for `true` and 0 for `false`; `value` and `error` are the stored arguments.
The object's own keys are presence flags: `a.hasValue` and `a.hasError` are 1
when `a` has the key `value` or `error`, and the same for `b`.  An object
literal has exactly the keys it names, so `{ ok: true, value }` has `ok` and
`value` and no `error`, whatever `value` is (even `undefined`).

Neither function is called by the other, and both are straight-line, so each
body is a command; the harness `main` runs `ok(value)`, then `err(error)`. -/

/-- `return { ok: true, value };` -/
def okBody : Cmd :=
  G "a.ok" ::= 1 ;;
  G "a.hasValue" ::= 1 ;;
  G "a.value" ::= G "value" ;;
  G "a.hasError" ::= 0

/-- `return { ok: false, error };` -/
def errBody : Cmd :=
  G "b.ok" ::= 0 ;;
  G "b.hasError" ::= 1 ;;
  G "b.error" ::= G "error" ;;
  G "b.hasValue" ::= 0

def main : Proc where
  params := []
  locals := []
  body := okBody ;; errBody

def prog : Program where
  ints := ["value", "error", "a.ok", "a.hasValue", "a.value", "a.hasError", "b.ok",
    "b.hasError", "b.error", "b.hasValue"]
  arrays := []
  procs := [("main", main)]
  main := "main"

/-! ## Specification

Rule: "A result keeps the value or error it wraps".
`Assumes: the value and the error are any values`.

`pre`: none; `value` and `error` are any integers, that is, any values.
`post`: `ok(value)` returns, without fault, a success (`ok` is `true`) whose
`value` is the very value passed and which has no `error` key; `err(error)`
returns a failure (`ok` is `false`) whose `error` is the very error passed
and which has no `value` key. -/

def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    e.state.gv "a.ok" = 1 ∧ e.state.gv "a.hasValue" = 1 ∧
    e.state.gv "a.value" = σ.gv "value" ∧ e.state.gv "a.hasError" = 0 ∧
    e.state.gv "b.ok" = 0 ∧ e.state.gv "b.hasError" = 1 ∧
    e.state.gv "b.error" = σ.gv "error" ∧ e.state.gv "b.hasValue" = 0

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

def outNames : List GVar := ["a.ok", "a.hasValue", "a.value", "a.hasError", "b.ok",
  "b.hasError", "b.error", "b.hasValue"]

/-- One case: `value error`. -/
def runCase (xs : List Int) : String :=
  let gvals : List (GVar × Int) := ([("value" : GVar), "error"]).zip xs
  let contents : List (GAVar × Array Int) := []
  let σ := (entryState prog gvals contents).toState
  match prog.exec 100 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      s!"{fmt xs} => {" ".intercalate (outNames.map (fun g => toString (e.state.gv g)))} | spec: {sp}"
  | .done (.error _, _) => s!"{fmt xs} => FAULT | spec: no final state"
  | _ => s!"{fmt xs} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.ResultWrap
