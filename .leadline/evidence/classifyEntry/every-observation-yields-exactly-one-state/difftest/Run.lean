/-
The native-run check's encoding side for `classifyEntry`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.ClassifyEntry

open LHL LHL.Interp

/-! ## Encoding

An `Observation` is a tagged union.  Its fields become integer arguments:

* `kind`: `'rule'` is 0, `'orphan'` is 1.
* `current: Hashes | undefined`: a presence flag `hasCurrent` (1 when
  defined) and the two hashes `curSrc`, `curRule`.
* `entry: Entry | undefined`: a presence flag `hasEntry` and the fields
  `classifyEntry` reads: `entSrc`, `entRule` and `result`.
* `recheck`: `'passed'` 0, `'failed'` 1, `'not-run'` 2.

A hash is a string that is only compared with `!==`, so each distinct string
is a distinct integer.  A `State` is its position in `STATES` (`proved` 0,
`stale` 1, `missing` 2, `refuted` 3, `inconclusive` 4, `recheck-failed` 5,
`orphaned` 6, `unresolved` 7), and `entry.result` (`'proved' | 'refuted' |
'inconclusive'`) is the code of the same string.  Fields an orphan does not
have are arguments the procedure never reads on that path.  Each `if (…)
return` is a `WHEN … RETURN`; the harness `main` stores the result in `st`. -/

def classifyEntry : Proc where
  params := ["kind", "hasCurrent", "curSrc", "curRule", "hasEntry", "entSrc", "entRule",
    "recheck", "result"]
  locals := []
  body :=
    WHEN (V "kind" ==? 1) (RETURN 6) ;;
    WHEN (V "hasCurrent" ==? 0) (RETURN 7) ;;
    WHEN (V "hasEntry" ==? 0) (RETURN 2) ;;
    WHEN (V "entSrc" !=? V "curSrc" ||? V "entRule" !=? V "curRule") (RETURN 1) ;;
    WHEN (V "recheck" ==? 1) (RETURN 5) ;;
    RETURN (V "result")

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "classifyEntry" [G "kind", G "hasCurrent", G "curSrc", G "curRule",
      G "hasEntry", G "entSrc", G "entRule", G "recheck", G "result"] ;;
    G "st" ::= V "t"

def prog : Program where
  ints := ["kind", "hasCurrent", "curSrc", "curRule", "hasEntry", "entSrc", "entRule",
    "recheck", "result", "st"]
  arrays := []
  procs := [("main", main), ("classifyEntry", classifyEntry)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Every observation yields exactly one state".
`Assumes: hashes are compared as opaque strings`; `Assumes: an observation is
a rule with optional current hashes, optional evidence and a re-check result,
or orphaned evidence`.

`pre`: every tag, flag and code is one the types allow (`kind` 0 or 1, the
flags 0 or 1, `recheck` 0 to 2, `result` one of `proved` 0, `refuted` 3,
`inconclusive` 4); the hashes are any integers.  `post`: `classifyEntry`
returns, without fault, exactly one value, and it is a state, `0..7`. -/

def spec : Spec where
  pre := fun σ =>
    (σ.gv "kind" = 0 ∨ σ.gv "kind" = 1) ∧
    (σ.gv "hasCurrent" = 0 ∨ σ.gv "hasCurrent" = 1) ∧
    (σ.gv "hasEntry" = 0 ∨ σ.gv "hasEntry" = 1) ∧
    0 ≤ σ.gv "recheck" ∧ σ.gv "recheck" ≤ 2 ∧
    (σ.gv "result" = 0 ∨ σ.gv "result" = 3 ∨ σ.gv "result" = 4)
  post := fun _ e => 0 ≤ e.state.gv "st" ∧ e.state.gv "st" ≤ 7

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

def inNames : List GVar := ["kind", "hasCurrent", "curSrc", "curRule", "hasEntry", "entSrc",
  "entRule", "recheck", "result"]

/-- One case: the nine inputs. -/
def runCase (xs : List Int) : String :=
  let gvals : List (GVar × Int) := inNames.zip xs
  let contents : List (GAVar × Array Int) := []
  let σ := (entryState prog gvals contents).toState
  match prog.exec 200 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      s!"{fmt xs} => {e.state.gv "st"} | spec: {sp}"
  | .done (.error _, _) => s!"{fmt xs} => FAULT | spec: no final state"
  | _ => s!"{fmt xs} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.ClassifyEntry
