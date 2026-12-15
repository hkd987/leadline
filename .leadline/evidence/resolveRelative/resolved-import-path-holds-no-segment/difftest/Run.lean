/-
The native-run check's encoding side for `resolveRelative`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.ResolveRelative

open LHL LHL.Interp

/-! ## Encoding

A path is the list of its `/`-separated segments, which is what
`split('/')` returns: a string and that list determine each other, and the
list always has at least one segment.  The code compares a segment only with
`'..'`, `'.'` and `''`, so each segment is an integer: `''` is 0, `'.'` is
1, `'..'` is 2, and every other string is some other integer, distinct
strings distinct integers.  `fromFile` is the global array `f` (`nf`
segments) and `specifier` the global array `s` (`ns` segments).

`parts` is the global array `parts` with its length `p`; its capacity
`nf + ns` is more than the list can reach (`nf - 1` segments, then at most
one more per segment of the specifier).  `slice(0, -1)` copies the first
`nf - 1` segments of `f`; `push` writes at `p` and adds one; `pop` on a
non-empty list drops the last segment (`p` minus one) and on an empty list
does nothing.  The procedure returns `p`: the result `parts.join('/')` is
`parts[0..p)` joined by `/`, and since no part holds a `/`, the segments of
the result are exactly `parts[0..p)` (or the one segment `''` when `p` is
0).  The harness `main` stores `p` in `len`. -/

def resolveRelative : Proc where
  params := []
  locals := ["p", "i", "x"]
  body :=
    "p" ::= 0 ;;
    WHILE (V "p" <? G "nf" - 1)
      (A "parts" (V "p") ::= A "f" (V "p") ;; "p" ::= V "p" + 1) ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? G "ns")
      ("x" ::= A "s" (V "i") ;;
        IF (V "x" ==? 2)
          (WHEN (V "p" >? 0) ("p" ::= V "p" - 1))
          (WHEN (V "x" !=? 1 &&? V "x" !=? 0) (A "parts" (V "p") ::= V "x" ;; "p" ::= V "p" + 1)) ;;
        "i" ::= V "i" + 1) ;;
    RETURN (V "p")

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "resolveRelative" [] ;;
    G "len" ::= V "t"

def prog : Program where
  ints := ["nf", "ns", "len"]
  arrays := [("f", G "nf"), ("s", G "ns"), ("parts", G "nf" + G "ns")]
  procs := [("main", main), ("resolveRelative", resolveRelative)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "A resolved import path holds no . or .. segment".
`Assumes: the importing file's path holds no . or .. segment`; `Assumes: the
specifier is any string`.

`pre`: both paths have at least one segment (`split` never returns an empty
list), and no segment of `fromFile` is `'.'` (1) or `'..'` (2); the
specifier's segments are any integers.  `post`: the call returns without
fault, and no segment of the result, `parts[0..len)`, is `'.'` or `'..'`. -/

def spec : Spec where
  pre := fun σ => 1 ≤ σ.gv "nf" ∧ 1 ≤ σ.gv "ns" ∧
    ∀ k : Nat, k < (σ.gv "nf").toNat → (σ.arr "f").getD k 0 ≠ 1 ∧ (σ.arr "f").getD k 0 ≠ 2
  post := fun _ e => 0 ≤ e.state.gv "len" ∧
    ∀ q : Nat, q < (e.state.gv "len").toNat →
      (e.state.arr "parts").getD q 0 ≠ 1 ∧ (e.state.arr "parts").getD q 0 ≠ 2

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-- The segment a code stands for, as `driver.ts` writes it. -/
def segment (c : Int) : String :=
  if c = 0 then "" else if c = 1 then "." else if c = 2 then ".."
  else if c > 0 then s!"s{c}" else s!"n{-c}"

/-- One case: `nf f[0..nf) ns s[0..ns)`; prints the result path joined by `/`, quoted. -/
def runCase (xs : List Int) : String :=
  let nf := (xs.getD 0 0).toNat
  let f := (xs.drop 1).take nf
  let ns := (xs.getD (1 + nf) 0).toNat
  let s := (xs.drop (2 + nf)).take ns
  let gvals : List (GVar × Int) := [("nf", nf), ("ns", ns)]
  let contents : List (GAVar × Array Int) := [("f", f.toArray), ("s", s.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 20000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      let parts := (e.state.arr "parts").take (e.state.gv "len").toNat
      s!"{fmt xs} => \"{"/".intercalate (parts.map segment)}\" | spec: {sp}"
  | .done (.error _, _) => s!"{fmt xs} => FAULT | spec: no final state"
  | _ => s!"{fmt xs} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.ResolveRelative
