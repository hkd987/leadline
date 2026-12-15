/-
The native-run check's encoding side for `verdictName`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.VerdictName

open LHL LHL.Interp

/-! ## Encoding

`Verdict` is the literal union `0 | 1 | 2` (`PASS`, `WARN`, `FAIL`), so a
verdict is an integer.  The result is one of three string literals, which
callers only print or compare, so each is an integer of its own: `'pass'` is
10, `'warn'` 11 and `'fail'` 12.  The nested conditional
`verdict === PASS ? 'pass' : verdict === WARN ? 'warn' : 'fail'` becomes a
`WHEN … RETURN` chain with the last branch as the fall-through return.

The rule compares the names of two verdicts, so the harness `main` names the
verdict `x` (global `a`) and the verdict `y` (global `b`). -/

def verdictName : Proc where
  params := ["verdict"]
  locals := []
  body :=
    WHEN (V "verdict" ==? 0) (RETURN 10) ;;
    WHEN (V "verdict" ==? 1) (RETURN 11) ;;
    RETURN 12

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "verdictName" [G "x"] ;;
    G "a" ::= V "t" ;;
    "t" ::= CALL "verdictName" [G "y"] ;;
    G "b" ::= V "t"

def prog : Program where
  ints := ["x", "y", "a", "b"]
  arrays := []
  procs := [("main", main), ("verdictName", verdictName)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Each verdict has a name of its own".
`Assumes: each verdict is 0 (pass), 1 (warn) or 2 (fail)`.

`pre`: `x` and `y` are verdicts, `0..2`.  `post`: each verdict gets the name
of its own: 0 `'pass'` (10), 1 `'warn'` (11), 2 `'fail'` (12), for both
calls; and two different verdicts get different names. -/

/-- The name of verdict `v`: `'pass'`, `'warn'` and `'fail'` are 10, 11 and 12. -/
def Named (v n : Int) : Prop := (v = 0 → n = 10) ∧ (v = 1 → n = 11) ∧ (v = 2 → n = 12)

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "x" ∧ σ.gv "x" ≤ 2 ∧ 0 ≤ σ.gv "y" ∧ σ.gv "y" ≤ 2
  post := fun σ e =>
    Named (σ.gv "x") (e.state.gv "a") ∧ Named (σ.gv "y") (e.state.gv "b") ∧
    (σ.gv "x" ≠ σ.gv "y" → e.state.gv "a" ≠ e.state.gv "b")


instance (v n : Int) : Decidable (Named v n) := by unfold Named; exact inferInstance
instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-- One case: the verdicts `x` and `y`. -/
def runCase (xs : List Int) : String :=
  let gvals : List (GVar × Int) := [("x", xs.getD 0 0), ("y", xs.getD 1 0)]
  let contents : List (GAVar × Array Int) := []
  let σ := (entryState prog gvals contents).toState
  match prog.exec 100 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      s!"{fmt xs} => {e.state.gv "a"} {e.state.gv "b"} | spec: {sp}"
  | .done (.error _, _) => s!"{fmt xs} => FAULT | spec: no final state"
  | _ => s!"{fmt xs} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.VerdictName
