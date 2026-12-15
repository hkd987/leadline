/-
The native-run check's encoding side for `unprovedExports`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.UnprovedExports

open LHL LHL.Interp

/-! ## Encoding

`scope` is 0 for `'tagged'` and 1 for `'exported'`.  `mode` is read only for
each problem's severity, which the rule does not concern, so it is not
encoded.

The `n` domain functions are global arrays indexed by position: `ids[k]` is
the function's id and `exp[k]` its `exported` flag (1 true, 0 false).  An id
is a string used only as a key of `proved`, so each distinct string is a
distinct integer.  `file` and `line` go only into the problem's location,
which the rule does not concern, so they are not encoded.  `proved` is a set
of ids: the `m` integers `pr[0..m)`; `proved.has(id)` is the procedure `has`,
a scan of `pr` for `id`.

The returned list is the global array `out` with its length: `filter` keeps
function `k` and `map` turns it into one problem, so the encoding appends `k`
to `out` for each function kept, in order, and returns how many it appended.
`f.exported && !proved.has(f.id)` short-circuits as in the source: `has` runs
only for an exported function.  `if (scope === 'tagged') return []` returns
the empty list, length 0.  The harness `main` stores the length in `cnt`. -/

def has : Proc where
  params := ["id"]
  locals := ["j", "found"]
  body :=
    "j" ::= 0 ;; "found" ::= 0 ;;
    WHILE (V "j" <? G "m")
      (WHEN (A "pr" (V "j") ==? V "id") ("found" ::= 1) ;;
        "j" ::= V "j" + 1) ;;
    RETURN (V "found")

def unprovedExports : Proc where
  params := ["scope"]
  locals := ["k", "c", "id", "h"]
  body :=
    WHEN (V "scope" ==? 0) (RETURN 0) ;;
    "k" ::= 0 ;; "c" ::= 0 ;;
    WHILE (V "k" <? G "n")
      (WHEN (A "exp" (V "k") ==? 1)
        ("id" ::= A "ids" (V "k") ;;
          "h" ::= CALL "has" [V "id"] ;;
          WHEN (V "h" ==? 0) (A "out" (V "c") ::= V "k" ;; "c" ::= V "c" + 1)) ;;
        "k" ::= V "k" + 1) ;;
    RETURN (V "c")

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "unprovedExports" [G "scope"] ;;
    G "cnt" ::= V "t"

def prog : Program where
  ints := ["n", "m", "scope", "cnt"]
  arrays := [("ids", G "n"), ("exp", G "n"), ("pr", G "m"), ("out", G "n")]
  procs := [("main", main), ("unprovedExports", unprovedExports), ("has", has)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "An exported domain function is reported exactly when the scope is
exported and no rule proves it".  `Assumes: function ids are compared as
opaque strings`.

`pre`: `n, m ≥ 0`; `scope` is 0 or 1 and each `exported` flag is 0 or 1 (the
`Scope` type and `boolean`); ids are any integers.  `post`: the list has
`cnt ≥ 0` problems; they name functions `0 ≤ out[q] < n` in strictly
increasing order, so each function is reported at most once and in the order
given; and function `k` is reported exactly when the scope is `'exported'`,
`k` is exported and no id in `proved` equals its id. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧ 0 ≤ σ.gv "m" ∧ (σ.gv "scope" = 0 ∨ σ.gv "scope" = 1) ∧
    ∀ k : Nat, k < (σ.gv "n").toNat → (σ.arr "exp").getD k 0 = 0 ∨ (σ.arr "exp").getD k 0 = 1
  post := fun σ e =>
    0 ≤ e.state.gv "cnt" ∧
    (∀ q : Nat, q < (e.state.gv "cnt").toNat → ∀ p : Nat, p < q →
      (e.state.arr "out").getD p 0 < (e.state.arr "out").getD q 0) ∧
    (∀ q : Nat, q < (e.state.gv "cnt").toNat →
      0 ≤ (e.state.arr "out").getD q 0 ∧ (e.state.arr "out").getD q 0 < σ.gv "n") ∧
    ∀ k : Nat, k < (σ.gv "n").toNat →
      ((∃ q : Nat, q < (e.state.gv "cnt").toNat ∧ (e.state.arr "out").getD q 0 = (k : Int)) ↔
        (σ.gv "scope" = 1 ∧ (σ.arr "exp").getD k 0 = 1 ∧
          ∀ j : Nat, j < (σ.gv "m").toNat → (σ.arr "pr").getD j 0 ≠ (σ.arr "ids").getD k 0))

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-- One case: `scope mode n ids[0..n) exp[0..n) m pr[0..m)`; `mode` is not encoded. -/
def runCase (xs : List Int) : String :=
  let scope := xs.getD 0 0
  let n := (xs.getD 2 0).toNat
  let ids := (xs.drop 3).take n
  let exp := (xs.drop (3 + n)).take n
  let m := (xs.getD (3 + 2 * n) 0).toNat
  let pr := (xs.drop (4 + 2 * n)).take m
  let gvals : List (GVar × Int) := [("n", n), ("m", m), ("scope", scope)]
  let contents : List (GAVar × Array Int) :=
    [("ids", ids.toArray), ("exp", exp.toArray), ("pr", pr.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 20000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      let out := (e.state.arr "out").take (e.state.gv "cnt").toNat
      s!"{fmt xs} => [{",".intercalate (out.map toString)}] | spec: {sp}"
  | .done (.error _, _) => s!"{fmt xs} => FAULT | spec: no final state"
  | _ => s!"{fmt xs} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.UnprovedExports
