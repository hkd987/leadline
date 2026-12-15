/-
The native-run check's encoding side for `ruleKey`: `prog`, `splitKey` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.RuleKey

open LHL LHL.Interp

def ruleKey : Proc where
  params := ["ns", "nr"]
  locals := ["i"]
  body :=
    "i" ::= 0 ;;
    WHILE (V "i" <? V "ns") (A "k" (V "i") ::= A "s" (V "i") ;; "i" ::= V "i" + 1) ;;
    A "k" (V "ns") ::= 35 ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? V "nr") (A "k" (V "ns" + 1 + V "i") ::= A "r" (V "i") ;; "i" ::= V "i" + 1) ;;
    RETURN (V "ns" + 1 + V "nr")

def main : Proc where
  params := []
  locals := ["m"]
  body :=
    "m" ::= CALL "ruleKey" [G "ns", G "nr"] ;;
    G "nk" ::= V "m"

def prog : Program where
  ints := ["ns", "nr", "nk"]
  arrays := [("s", G "ns"), ("r", G "nr"), ("k", G "ns" + 1 + G "nr")]
  procs := [("main", main), ("ruleKey", ruleKey)]
  main := "main"

/-- The parts before and after the last 35 (`#`) of `xs`, or `none` if it holds none. -/
def splitKey : List Int → Option (List Int × List Int)
  | [] => none
  | x :: rest =>
    match splitKey rest with
    | some (a, b) => some (x :: a, b)
    | none => if x = 35 then some ([], rest) else none

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "ns" ∧ 0 ≤ σ.gv "nr" ∧ ∀ x ∈ σ.arr "r", x ≠ 35
  post := fun σ e =>
    splitKey ((e.state.arr "k").take (e.state.gv "nk").toNat) = some (σ.arr "s", σ.arr "r")

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := " ".intercalate (xs.map toString)
def units (xs : List Int) : String := ",".intercalate (xs.map toString)

/-- One case: the symbol's code units `s` and the rule id's `r`. -/
def runCase (s r : List Int) : String :=
  let gvals : List (GVar × Int) := [("ns", s.length), ("nr", r.length)]
  let contents : List (GAVar × Array Int) := [("s", s.toArray), ("r", r.toArray)]
  let σ := (entryState prog gvals contents).toState
  let inp := s!"[{fmt s} | {fmt r}]"
  match prog.exec 2000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      let k := (e.state.arr "k").take (e.state.gv "nk").toNat
      let split := match splitKey k with
        | some (a, b) => s!"sym={units a} id={units b}"
        | none => "split=none"
      s!"{inp} => key={units k} {split} | spec: {sp}"
  | .done (.error _, _) => s!"{inp} => FAULT | spec: no final state"
  | _ => s!"{inp} => NOFUEL | spec: no final state"

def nums (part : String) : List Int := (part.splitOn " ").filterMap String.toInt?

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      match l.splitOn "|" with
      | [a, b] => IO.println (runCase (nums a) (nums b))
      | _ => IO.println s!"[{l}] => BADCASE | spec: no final state"

#eval runAll

end Leadline.RuleKey
