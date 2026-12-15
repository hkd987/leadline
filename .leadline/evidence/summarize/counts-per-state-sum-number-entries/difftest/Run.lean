/-
The native-run check's encoding side for `summarize`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.Summarize

open LHL LHL.Interp

/-! ## Encoding

A `State` is one of the eight strings of `STATES`; it is used only as a key
of `counts`, so each state is its position in `STATES`: `proved` 0, `stale`
1, `missing` 2, `refuted` 3, `inconclusive` 4, `recheck-failed` 5, `orphaned`
6, `unresolved` 7.  The `readonly State[]` argument is the global array `ss`
of length `n`.

`counts` is a record of eight numbers, one per state: eight locals, each set
to 0.  `counts[s] += 1` adds one to the field that `s` names: a chain of
`IF`s on the code of `s`.  The returned object `{ ...counts, total:
states.length }` is nine global scalars, written when the loop ends; the
harness `main` calls `summarize` on all `n` states. -/

def summarize : Proc where
  params := ["n"]
  locals := ["proved", "stale", "missing", "refuted", "inconclusive", "recheckFailed",
    "orphaned", "unresolved", "i", "s"]
  body :=
    "proved" ::= 0 ;; "stale" ::= 0 ;; "missing" ::= 0 ;; "refuted" ::= 0 ;;
    "inconclusive" ::= 0 ;; "recheckFailed" ::= 0 ;; "orphaned" ::= 0 ;; "unresolved" ::= 0 ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? V "n")
      ("s" ::= A "ss" (V "i") ;;
        IF (V "s" ==? 0) ("proved" ::= V "proved" + 1)
        (IF (V "s" ==? 1) ("stale" ::= V "stale" + 1)
        (IF (V "s" ==? 2) ("missing" ::= V "missing" + 1)
        (IF (V "s" ==? 3) ("refuted" ::= V "refuted" + 1)
        (IF (V "s" ==? 4) ("inconclusive" ::= V "inconclusive" + 1)
        (IF (V "s" ==? 5) ("recheckFailed" ::= V "recheckFailed" + 1)
        (IF (V "s" ==? 6) ("orphaned" ::= V "orphaned" + 1)
        (WHEN (V "s" ==? 7) ("unresolved" ::= V "unresolved" + 1)))))))) ;;
        "i" ::= V "i" + 1) ;;
    G "proved" ::= V "proved" ;; G "stale" ::= V "stale" ;; G "missing" ::= V "missing" ;;
    G "refuted" ::= V "refuted" ;; G "inconclusive" ::= V "inconclusive" ;;
    G "recheckFailed" ::= V "recheckFailed" ;; G "orphaned" ::= V "orphaned" ;;
    G "unresolved" ::= V "unresolved" ;; G "total" ::= V "n"

def main : Proc where
  params := []
  locals := []
  body := CALL "summarize" [G "n"]

def prog : Program where
  ints := ["n", "proved", "stale", "missing", "refuted", "inconclusive", "recheckFailed",
    "orphaned", "unresolved", "total"]
  arrays := [("ss", G "n")]
  procs := [("main", main), ("summarize", summarize)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "The counts per state sum to the number of entries".
`Assumes: every state is one of the eight Leadline states`.

`pre`: `n ≥ 0` and every element of `ss` is a state code, `0..7`.
`post`: the eight counts sum to `total`, and `total` is the number of
states given, `n`. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧
    ∀ k : Nat, k < (σ.arr "ss").length → 0 ≤ (σ.arr "ss").getD k 0 ∧ (σ.arr "ss").getD k 0 ≤ 7
  post := fun σ e =>
    e.state.gv "proved" + e.state.gv "stale" + e.state.gv "missing" + e.state.gv "refuted" +
      e.state.gv "inconclusive" + e.state.gv "recheckFailed" + e.state.gv "orphaned" +
      e.state.gv "unresolved" = e.state.gv "total" ∧
    e.state.gv "total" = σ.gv "n"

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

def outNames : List GVar := ["proved", "stale", "missing", "refuted", "inconclusive",
  "recheckFailed", "orphaned", "unresolved", "total"]

/-- One case: the state codes `ss`; `n` is their number. -/
def runCase (ss : List Int) : String :=
  let gvals : List (GVar × Int) := [("n", ss.length)]
  let contents : List (GAVar × Array Int) := [("ss", ss.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 2000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      s!"{fmt ss} => {" ".intercalate (outNames.map (fun g => toString (e.state.gv g)))} | spec: {sp}"
  | .done (.error _, _) => s!"{fmt ss} => FAULT | spec: no final state"
  | _ => s!"{fmt ss} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.Summarize
