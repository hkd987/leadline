/-
The native-run check's encoding side for `verdictFor`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.VerdictFor

open LHL LHL.Interp

/-! ## Encoding

A `State` is one of the eight strings of `STATES`; each is its index there:
`proved` 0, `stale` 1, `missing` 2, `refuted` 3, `inconclusive` 4,
`recheck-failed` 5, `orphaned` 6, `unresolved` 7.  A `Mode` is `'advisory'`
(0) or `'enforced'` (1); the code only asks whether it is `'advisory'`, so
any value but 0 is "not advisory".  `signedOff` is a boolean: 0 is `false`,
any other value `true`.  A `Verdict` is `PASS` 0, `WARN` 1 or `FAIL` 2.

The `switch` becomes a `WHEN … RETURN` chain: each group of cases is one
test, and the two conditionals inside the groups (`mode === 'advisory'`, and
`mode === 'advisory' || signedOff`) are split into the case where they hold,
which returns `WARN`, followed by the rest of the group, which returns
`FAIL`.  A state outside the eight matches no case and the function returns
`undefined`; the chain ends in `RETURN -1` for it.

The rule compares the two modes on one state, so the harness `main` calls
`verdictFor` on the state `s` and `signedOff` `so`, in advisory mode (global
`a`) and in enforced mode (global `b`). -/

def verdictFor : Proc where
  params := ["state", "mode", "signedOff"]
  locals := []
  body :=
    WHEN (V "state" ==? 0) (RETURN 0) ;;
    WHEN (V "state" ==? 3 ||? V "state" ==? 5 ||? V "state" ==? 7) (RETURN 2) ;;
    WHEN ((V "state" ==? 1 ||? V "state" ==? 2 ||? V "state" ==? 6) &&? V "mode" ==? 0)
      (RETURN 1) ;;
    WHEN (V "state" ==? 1 ||? V "state" ==? 2 ||? V "state" ==? 6) (RETURN 2) ;;
    WHEN (V "state" ==? 4 &&? (V "mode" ==? 0 ||? V "signedOff" !=? 0)) (RETURN 1) ;;
    WHEN (V "state" ==? 4) (RETURN 2) ;;
    RETURN (-1)

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "verdictFor" [G "s", 0, G "so"] ;;
    G "a" ::= V "t" ;;
    "t" ::= CALL "verdictFor" [G "s", 1, G "so"] ;;
    G "b" ::= V "t"

def prog : Program where
  ints := ["s", "so", "a", "b"]
  arrays := []
  procs := [("main", main), ("verdictFor", verdictFor)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Enforced mode never gives a lighter verdict than advisory mode".
`Assumes: the state is one of the eight Leadline states`.

`pre`: `s` is one of the eight states, `0..7`; `so` is a boolean, 0 or 1.
`post`: both results are verdicts, and the enforced one is at least the
advisory one: `0 ≤ a ≤ b ≤ 2`. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "s" ∧ σ.gv "s" ≤ 7 ∧ 0 ≤ σ.gv "so" ∧ σ.gv "so" ≤ 1
  post := fun _ e =>
    0 ≤ e.state.gv "a" ∧ e.state.gv "a" ≤ e.state.gv "b" ∧ e.state.gv "b" ≤ 2


instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-- One case: the state `s` and `signedOff` `so`. -/
def runCase (xs : List Int) : String :=
  let gvals : List (GVar × Int) := [("s", xs.getD 0 0), ("so", xs.getD 1 0)]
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

end Leadline.VerdictFor
