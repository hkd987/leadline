/-
The native-run check's encoding side for `staleReasons`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.StaleReasons

open LHL LHL.Interp

/-! ## Encoding

`staleReasons` reads two fields of the entry, `sourceHash` (`es`) and
`ruleHash` (`er`), and the two current hashes (`cs`, `cr`).  Hashes are
strings compared only with `===`, so each is an integer, equal integers for
equal strings.  The two reasons are string literals, which callers only print,
so each is an integer of its own: 'the function or a function it calls
changed' is 1 and 'the rule or its Assumes: lines changed' is 2.

The function builds a new array from two conditional parts.  The encoding
writes the reasons, in the same order, into the global array `r` (capacity 2,
the most there can be) and returns how many it wrote, `n`: the returned
array is `r[0..n)`.

The harness `main` calls `staleReasons` once and keeps `n` in the global `n`. -/

def staleReasons : Proc where
  params := ["es", "er", "cs", "cr"]
  locals := ["n"]
  body :=
    "n" ::= 0 ;;
    WHEN (V "es" !=? V "cs") ("r" ⟦V "n"⟧ ::= 1 ;; "n" ::= V "n" + 1) ;;
    WHEN (V "er" !=? V "cr") ("r" ⟦V "n"⟧ ::= 2 ;; "n" ::= V "n" + 1) ;;
    RETURN (V "n")

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "staleReasons" [G "es", G "er", G "cs", G "cr"] ;;
    G "n" ::= V "t"

def prog : Program where
  ints := ["es", "er", "cs", "cr", "n"]
  arrays := [("r", 2)]
  procs := [("main", main), ("staleReasons", staleReasons)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Stale evidence gets one reason for each hash that changed".
`Assumes: hashes are compared as opaque strings`.

`pre`: none; any four hashes.  `post`: the number of reasons is the number
of hashes that changed, and the reasons are, in order, 1 when the source
hash changed and 2 when the rule hash changed: one for each hash that
changed, none for a hash that did not. -/

/-- How many of the two hashes changed: the entry's `es`, `er` against the
    current `cs`, `cr`. -/
def changed (es er cs cr : Int) : Int :=
  (if es = cs then 0 else 1) + (if er = cr then 0 else 1)

/-- The reasons owed: 1 when the source hash changed, then 2 when the rule
    hash changed. -/
def owed (es er cs cr : Int) : List Int :=
  (if es = cs then [] else [1]) ++ (if er = cr then [] else [2])

def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    e.state.gv "n" = changed (σ.gv "es") (σ.gv "er") (σ.gv "cs") (σ.gv "cr") ∧
    (e.state.arr "r").take (e.state.gv "n").toNat =
      owed (σ.gv "es") (σ.gv "er") (σ.gv "cs") (σ.gv "cr")


instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-- One case: the entry's hashes `es`, `er` and the current `cs`, `cr`. -/
def runCase (xs : List Int) : String :=
  let gvals : List (GVar × Int) :=
    [("es", xs.getD 0 0), ("er", xs.getD 1 0), ("cs", xs.getD 2 0), ("cr", xs.getD 3 0)]
  let contents : List (GAVar × Array Int) := [("r", #[0, 0])]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 100 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      s!"{fmt xs} => {e.state.gv "n"} {" ".intercalate ((e.state.arr "r").map toString)} | spec: {sp}"
  | .done (.error _, _) => s!"{fmt xs} => FAULT | spec: no final state"
  | _ => s!"{fmt xs} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.StaleReasons
