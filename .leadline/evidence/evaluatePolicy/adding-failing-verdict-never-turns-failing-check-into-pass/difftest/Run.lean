/-
The native-run check's encoding side for `evaluatePolicy`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.EvaluatePolicy

open LHL LHL.Interp

/-! ## Encoding

`Verdict` is the literal union `0 | 1 | 2` (`PASS`, `WARN`, `FAIL`), so each
verdict is an integer.  The `readonly Verdict[]` argument is the global
array `vs`; a call on the first `n` verdicts passes `n`, and the procedure
reads `vs[0..n)`.  `for (const v of verdicts)` becomes a `WHILE` over an
index, `v > worst` an integer comparison, and the function returns `worst`.

The rule compares two calls, so the harness `main` evaluates the policy on
the first `n` verdicts (global `a`) and again after one more verdict is
added, on all `n + 1` (global `b`). -/

def evaluatePolicy : Proc where
  params := ["n"]
  locals := ["worst", "i"]
  body :=
    "worst" ::= 0 ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? V "n")
      (WHEN (A "vs" (V "i") >? V "worst") ("worst" ::= A "vs" (V "i")) ;;
        "i" ::= V "i" + 1) ;;
    RETURN (V "worst")

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "evaluatePolicy" [G "n"] ;;
    G "a" ::= V "t" ;;
    "t" ::= CALL "evaluatePolicy" [G "n" + 1] ;;
    G "b" ::= V "t"

def prog : Program where
  ints := ["n", "a", "b"]
  arrays := [("vs", G "n" + 1)]
  procs := [("main", main), ("evaluatePolicy", evaluatePolicy)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Adding a failing verdict never turns a failing check into a pass".
`Assumes: each verdict is 0 (pass), 1 (warn) or 2 (fail)`.

`pre`: `n ≥ 0` and every verdict in `vs` (the `n` verdicts and the added
one) is 0, 1 or 2.  `post`: the verdict after adding one is no better than
before (`a ≤ b`), and both are verdicts (`0 ≤ a`, `b ≤ 2`).  With `b ≤ 2`,
`a = 2` (fail) forces `b = 2`: a failing check stays failing. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧
    ∀ k : Nat, k < (σ.arr "vs").length → 0 ≤ (σ.arr "vs").getD k 0 ∧ (σ.arr "vs").getD k 0 ≤ 2
  post := fun _ e =>
    0 ≤ e.state.gv "a" ∧ e.state.gv "a" ≤ e.state.gv "b" ∧ e.state.gv "b" ≤ 2

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-- One case: the verdicts `vs`; `n` is one less than their number. -/
def runCase (vs : List Int) : String :=
  let gvals : List (GVar × Int) := [("n", vs.length - 1)]
  let contents : List (GAVar × Array Int) := [("vs", vs.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 1000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      s!"{fmt vs} => {e.state.gv "a"} {e.state.gv "b"} | spec: {sp}"
  | .done (.error _, _) => s!"{fmt vs} => FAULT | spec: no final state"
  | _ => s!"{fmt vs} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.EvaluatePolicy
