/-
The native-run check's encoding side for `readRules`: `prog` and `spec` repeated from
`../Verify.lean`, run with the compiled interpreter over the cases the driver encoded (the file
named by `DIFFTEST_CASES`: each case, a tab, then `np`, `has`, `sym`, `rid` and `key` separated
by tabs, as `driver.ts --encode` prints them). Not the checked file: `#eval` is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.ReadRules

open LHL LHL.Interp

def main : Proc where
  params := []
  locals := ["i", "n", "s", "k", "found", "j"]
  body :=
    "n" ::= 0 ;; "s" ::= 0 ;; "i" ::= 0 ;;
    WHILE (V "i" <? G "np")
      (WHEN (A "has" (V "i") !=? 0)
        ("k" ::= A "key" (V "i") ;; "found" ::= 0 ;; "j" ::= 0 ;;
          WHILE (V "j" <? V "s")
            (WHEN (A "seen" (V "j") ==? V "k") ("found" ::= 1) ;; "j" ::= V "j" + 1) ;;
          IF (V "found" ==? 0)
            (A "seen" (V "s") ::= V "k" ;; "s" ::= V "s" + 1 ;;
              A "out" (V "n") ::= V "i" ;; "n" ::= V "n" + 1)
            (G "ndup" ::= G "ndup" + 1)) ;;
        "i" ::= V "i" + 1) ;;
    G "nout" ::= V "n"

def prog : Program where
  ints := ["np", "nout", "ndup"]
  arrays := [("has", G "np"), ("sym", G "np"), ("rid", G "np"), ("key", G "np"),
    ("seen", G "np"), ("out", G "np")]
  procs := [("main", main)]
  main := "main"

/-- Entry `k` of `l`; 0 past its end. -/
def ix (l : List Int) (k : Nat) : Int := l[k]?.getD 0

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "np" ∧
    ∀ a, a < (σ.gv "np").toNat → ∀ b, b < (σ.gv "np").toNat →
      ix (σ.arr "has") a ≠ 0 ∧ ix (σ.arr "has") b ≠ 0 ∧
        ix (σ.arr "sym") a = ix (σ.arr "sym") b ∧ ix (σ.arr "rid") a = ix (σ.arr "rid") b →
      ix (σ.arr "key") a = ix (σ.arr "key") b
  post := fun σ e =>
    (∀ t, t < (e.state.gv "nout").toNat →
      0 ≤ ix (e.state.arr "out") t ∧ ix (e.state.arr "out") t < σ.gv "np" ∧
        ix (σ.arr "has") (ix (e.state.arr "out") t).toNat ≠ 0) ∧
    ∀ b, b < (e.state.gv "nout").toNat → ∀ a, a < b →
      ¬ (ix (σ.arr "sym") (ix (e.state.arr "out") a).toNat =
            ix (σ.arr "sym") (ix (e.state.arr "out") b).toNat ∧
          ix (σ.arr "rid") (ix (e.state.arr "out") a).toNat =
            ix (σ.arr "rid") (ix (e.state.arr "out") b).toNat)

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def nums (part : String) : List Int := (part.splitOn " ").filterMap String.toInt?

/-- One case: its text `c`, the number of parsed rules and the four arrays. -/
def runCase (c : String) (np : Int) (has sym rid key : List Int) : String :=
  let gvals : List (GVar × Int) := [("np", np)]
  let contents : List (GAVar × Array Int) :=
    [("has", has.toArray), ("sym", sym.toArray), ("rid", rid.toArray), ("key", key.toArray)]
  let σ := (entryState prog gvals contents).toState
  let inp := s!"[{c}]"
  match prog.exec 1000000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      let out := (e.state.arr "out").take (e.state.gv "nout").toNat
      s!"{inp} => out={",".intercalate (out.map toString)} dup={e.state.gv "ndup"} | spec: {sp}"
  | .done (.error _, _) => s!"{inp} => FAULT | spec: no final state"
  | _ => s!"{inp} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    match l.splitOn "\t" with
    | [c, np, has, sym, rid, key] =>
      match nums np with
      | [n] => IO.println (runCase c n (nums has) (nums sym) (nums rid) (nums key))
      | _ => IO.println s!"[{c}] => BADCASE | spec: no final state"
    | c :: _ => IO.println s!"[{c}] => BADCASE | spec: no final state"
    | [] => IO.println s!"[{l}] => BADCASE | spec: no final state"

#eval runAll

end Leadline.ReadRules
