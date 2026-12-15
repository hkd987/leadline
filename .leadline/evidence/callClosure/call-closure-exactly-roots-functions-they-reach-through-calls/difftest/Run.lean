/-
The native-run check's encoding side for `callClosure`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.CallClosure

open LHL LHL.Interp

/-! ## Encoding

Function ids are compared only as strings (`Assumes: function ids are
compared as opaque strings`): as keys of the `Set` and the `Map`, and by
`.sort()`.  So the `m` distinct ids that occur are the codes `0..m-1`,
numbered in the order `.sort()` puts them (UTF-16 code units), and two ids are
equal exactly when their codes are.

`roots` is the global array `roots` (length `r`).  `calls` is a table of
slices: the callees of code `v`, `calls.get(v)`, are `adj[off[v]..off[v+1])`,
an empty slice when `v` is not a key (`?? []`); `e` callees in all.

`seen` is a global array of `m` flags, 1 for a member: `new Set()` is all 0
(`pre`), `seen.has(next)` is `seen[next] == 1` and `seen.add(next)` is
`seen[next] := 1`.  `pending` is the stack `st[0..sp)` in a global array of
`r + e` slots: it starts as a copy of `roots`, `pending.pop()` is
`sp := sp - 1` and a read of `st[sp]` (`undefined`, which ends the loop, when
`sp` is 0: an id is a string, never `undefined`), and `pending.push(...xs)`
pushes the callees one by one, in order.  The result `[...seen].sort()` is the
members of `seen` in increasing code order, written to `out[0..len)`. -/

def main : Proc where
  params := []
  locals := ["q", "sp", "next", "j", "hi", "k", "o"]
  body :=
    "q" ::= 0 ;;
    WHILE (V "q" <? G "r") (A "st" (V "q") ::= A "roots" (V "q") ;; "q" ::= V "q" + 1) ;;
    "sp" ::= G "r" ;;
    WHILE (V "sp" >? 0)
      ("sp" ::= V "sp" - 1 ;; "next" ::= A "st" (V "sp") ;;
        WHEN (A "seen" (V "next") !=? 1)
          (A "seen" (V "next") ::= 1 ;;
            "j" ::= A "off" (V "next") ;; "hi" ::= A "off" (V "next" + 1) ;;
            WHILE (V "j" <? V "hi")
              (A "st" (V "sp") ::= A "adj" (V "j") ;; "sp" ::= V "sp" + 1 ;; "j" ::= V "j" + 1))) ;;
    "k" ::= 0 ;; "o" ::= 0 ;;
    WHILE (V "k" <? G "m")
      (WHEN (A "seen" (V "k") ==? 1) (A "out" (V "o") ::= V "k" ;; "o" ::= V "o" + 1) ;;
        "k" ::= V "k" + 1) ;;
    G "len" ::= V "o"

def prog : Program where
  ints := ["m", "r", "e", "len"]
  arrays := [("roots", G "r"), ("off", G "m" + 1), ("adj", G "e"), ("seen", G "m"),
    ("st", G "r" + G "e"), ("out", G "m")]
  procs := [("main", main)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "The call closure is exactly the roots and the functions they reach
through calls".  `Assumes: function ids are compared as opaque strings`.

The functions the roots reach through calls are the smallest set that holds
every root and every function that one of its members calls.  A set of codes
is a natural number `S`, bit `c` for code `c` (`Closed σ S`: `S` holds the roots
and is closed under calls).

`pre`: the sizes are at least 0, the slices are well formed (`off` rises
from 0 to `e`), every root and callee is a code, and `seen` starts empty.
`post`: `out[0..len)` is strictly increasing (sorted, each id once), holds
codes, holds every root, holds every callee of each of its members, and holds
only members of every closed set: it is exactly the smallest closed set. -/

/-- The set `S` (bit `c` for code `c`) holds every root and every callee of its members. -/
def Closed (σ : State) (S : Nat) : Prop :=
  (∀ q : Nat, q < (σ.gv "r").toNat → S.testBit ((σ.arr "roots").getD q 0).toNat) ∧
    ∀ v : Nat, v < (σ.gv "m").toNat → S.testBit v →
      ∀ j : Nat, j < (σ.gv "e").toNat → (σ.arr "off").getD v 0 ≤ j →
        (j : Int) < (σ.arr "off").getD (v + 1) 0 → S.testBit ((σ.arr "adj").getD j 0).toNat

/-- Code `c` is in the result `out[0..len)`. -/
def InOut (τ : State) (c : Int) : Prop :=
  ∃ i : Nat, i < (τ.gv "len").toNat ∧ (τ.arr "out").getD i 0 = c

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "m" ∧ 0 ≤ σ.gv "r" ∧ 0 ≤ σ.gv "e" ∧
    (σ.arr "off").getD 0 0 = 0 ∧ (σ.arr "off").getD (σ.gv "m").toNat 0 = σ.gv "e" ∧
    (∀ v : Nat, v < (σ.gv "m").toNat → (σ.arr "off").getD v 0 ≤ (σ.arr "off").getD (v + 1) 0) ∧
    (∀ q : Nat, q < (σ.gv "r").toNat →
      0 ≤ (σ.arr "roots").getD q 0 ∧ (σ.arr "roots").getD q 0 < σ.gv "m") ∧
    (∀ j : Nat, j < (σ.gv "e").toNat →
      0 ≤ (σ.arr "adj").getD j 0 ∧ (σ.arr "adj").getD j 0 < σ.gv "m") ∧
    (∀ v : Nat, v < (σ.gv "m").toNat → (σ.arr "seen").getD v 0 = 0)
  post := fun σ e =>
    0 ≤ e.state.gv "len" ∧
    (∀ i : Nat, i < (e.state.gv "len").toNat → ∀ i₀ : Nat, i₀ < i →
      (e.state.arr "out").getD i₀ 0 < (e.state.arr "out").getD i 0) ∧
    (∀ i : Nat, i < (e.state.gv "len").toNat →
      0 ≤ (e.state.arr "out").getD i 0 ∧ (e.state.arr "out").getD i 0 < σ.gv "m") ∧
    (∀ q : Nat, q < (σ.gv "r").toNat → InOut e.state ((σ.arr "roots").getD q 0)) ∧
    (∀ i : Nat, i < (e.state.gv "len").toNat → ∀ j : Nat, j < (σ.gv "e").toNat →
      (σ.arr "off").getD ((e.state.arr "out").getD i 0).toNat 0 ≤ j →
      (j : Int) < (σ.arr "off").getD (((e.state.arr "out").getD i 0).toNat + 1) 0 →
      InOut e.state ((σ.arr "adj").getD j 0)) ∧
    (∀ S : Nat, S < 2 ^ (σ.gv "m").toNat → Closed σ S →
      ∀ i : Nat, i < (e.state.gv "len").toNat → S.testBit ((e.state.arr "out").getD i 0).toNat)

instance (σ : State) (S : Nat) : Decidable (Closed σ S) := by unfold Closed; exact inferInstance
instance (τ : State) (c : Int) : Decidable (InOut τ c) := by unfold InOut; exact inferInstance
instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by unfold spec; exact inferInstance

def offsets (ls : List (List Int)) : List Int :=
  (((ls.map List.length).scanl (fun a b => a + b) (0 : Nat)).map (fun x : Nat => (x : Int)))

/-- `k` callee lists from the front of `xs`: a count (`-1`, not a key, is no callees) and the callees. -/
def callees : Nat → List Int → List (List Int)
  | 0, _ => []
  | k + 1, xs =>
    let d := (xs.headD 0).toNat
    ((xs.drop 1).take d) :: callees k ((xs.drop 1).drop d)

def fmt (xs : List Int) : String := if xs.isEmpty then "-" else " ".intercalate (xs.map toString)

/-- One case: `m`, the callees of each code, `;`, the roots. -/
def runCase (line : String) : String :=
  let parts := line.splitOn ";"
  let xs := ((parts.headD "").splitOn " ").filterMap String.toInt?
  let roots := ((parts.getD 1 "").splitOn " ").filterMap String.toInt?
  let calls := callees (xs.headD 0).toNat (xs.drop 1)
  let gvals : List (GVar × Int) := [("m", calls.length), ("r", roots.length),
    ("e", calls.flatten.length)]
  let contents : List (GAVar × Array Int) := [("roots", roots.toArray),
    ("off", (offsets calls).toArray), ("adj", calls.flatten.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 100000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      s!"[{line}] => {fmt ((e.state.arr "out").take (e.state.gv "len").toNat)} | spec: {sp}"
  | .done (.error _, _) => s!"[{line}] => FAULT | spec: no final state"
  | _ => s!"[{line}] => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase l)

#eval runAll

end Leadline.CallClosure
