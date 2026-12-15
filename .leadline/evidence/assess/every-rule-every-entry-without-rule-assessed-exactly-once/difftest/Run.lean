/-
The native-run check's encoding side for `assess`: `prog` and `spec` repeated
from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.Assess

open LHL LHL.Interp

/-! ## Encoding

The rule speaks of which keys are assessed and how often, so an assessment is
its key.  A key is the string `ruleKey` builds, `${symbol}#${ruleId}`; `assess`
only compares keys for equality (the `Map` lookups) and with `<` and `>` (the
sort), so each key is an integer, ordered as the strings are.

The input is in global arrays: `rk`, the keys of the `nr` rules, and `ek`, the
keys of the `ne` entries, in input order.  `new Map(entries.map(…))` holds
every entry, in order, since no two entries share a key; `del[j]` (0 at the
start) marks entry `j` deleted from it.  `find` is `entries.get(key)`: the
index of the entry with this key still in the map, or -1.

The rule loop pushes each rule's key onto `out` (its length is the global `m`)
and deletes its entry from the map; the second loop pushes the key of each
entry left in the map, in insertion order; `sortKeys` is the sort, by key.
The sort is an insertion sort: since no two assessments share a key, every
sort by this comparator gives the same order.  The inner loop's condition,
`q > 0 && out[q-1] > out[q]`, is evaluated in its body, with the flag `go`.

Each assessment's `state`, `rule`, `entry` and `reasons`, and the `current`
and `rechecks` maps they come from, are not encoded: they never change which
key is pushed, and `classifyEntry`, `staleReasons` and the map reads that
compute them return without fault. -/

def find : Proc where
  params := ["key"]
  locals := ["j", "r"]
  body :=
    "j" ::= 0 ;;
    "r" ::= -1 ;;
    WHILE (V "r" ==? -1 &&? V "j" <? G "ne") (
      WHEN (A "ek" (V "j") ==? V "key" &&? A "del" (V "j") ==? 0) ("r" ::= V "j") ;;
      "j" ::= V "j" + 1) ;;
    RETURN (V "r")

def sortKeys : Proc where
  params := []
  locals := ["p", "q", "go", "x", "y"]
  body :=
    "p" ::= 1 ;;
    WHILE (V "p" <? G "m") (
      "q" ::= V "p" ;;
      "go" ::= 1 ;;
      WHILE (V "go" ==? 1) (
        IF (V "q" >? 0)
          ("x" ::= A "out" (V "q" - 1) ;;
           "y" ::= A "out" (V "q") ;;
           IF (V "x" >? V "y")
             ("out" ⟦V "q" - 1⟧ ::= V "y" ;;
              "out" ⟦V "q"⟧ ::= V "x" ;;
              "q" ::= V "q" - 1)
             ("go" ::= 0))
          ("go" ::= 0)) ;;
      "p" ::= V "p" + 1)

def main : Proc where
  params := []
  locals := ["i", "j", "f"]
  body :=
    G "m" ::= 0 ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? G "nr") (
      "f" ::= CALL "find" [A "rk" (V "i")] ;;
      WHEN (V "f" >=? 0) ("del" ⟦V "f"⟧ ::= 1) ;;
      "out" ⟦G "m"⟧ ::= A "rk" (V "i") ;;
      G "m" ::= G "m" + 1 ;;
      "i" ::= V "i" + 1) ;;
    "j" ::= 0 ;;
    WHILE (V "j" <? G "ne") (
      WHEN (A "del" (V "j") ==? 0) ("out" ⟦G "m"⟧ ::= A "ek" (V "j") ;; G "m" ::= G "m" + 1) ;;
      "j" ::= V "j" + 1) ;;
    CALL "sortKeys" []

def prog : Program where
  ints := ["nr", "ne", "m"]
  arrays := [("rk", G "nr"), ("ek", G "ne"), ("del", G "ne"), ("out", G "nr" + G "ne")]
  procs := [("main", main), ("find", find), ("sortKeys", sortKeys)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Every rule and every entry without a rule is assessed exactly once".
`Assumes: no two rules share a key, and no two entries share a key`.
`Assumes: hashes are compared as opaque strings`.

`pre`: the rule keys are distinct, and so are the entry keys; the map's
deletion marks start at 0.  `post`, over the `m` assessments' keys: each
rule's key appears exactly once; each entry's key that is no rule's appears
exactly once; and every key that appears is a rule's or an entry's. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "nr" ∧ 0 ≤ σ.gv "ne" ∧
    (σ.arr "rk").Nodup ∧ (σ.arr "ek").Nodup ∧ ∀ x ∈ σ.arr "del", x = 0
  post := fun σ e =>
    (∀ k ∈ σ.arr "rk", ((e.state.arr "out").take (e.state.gv "m").toNat).count k = 1) ∧
    (∀ k ∈ σ.arr "ek", k ∉ σ.arr "rk" →
      ((e.state.arr "out").take (e.state.gv "m").toNat).count k = 1) ∧
    (∀ k ∈ (e.state.arr "out").take (e.state.gv "m").toNat, k ∈ σ.arr "rk" ∨ k ∈ σ.arr "ek")


instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

/-- One case: `nr ne`, then the `nr` rule keys and the `ne` entry keys. -/
def runCase (line : String) (xs : List Int) : String :=
  let nr := (xs.getD 0 0).toNat
  let ne := (xs.getD 1 0).toNat
  let rk := (xs.drop 2).take nr
  let ek := (xs.drop (2 + nr)).take ne
  let gvals : List (GVar × Int) := [("nr", nr), ("ne", ne)]
  let contents : List (GAVar × Array Int) :=
    [("rk", rk.toArray), ("ek", ek.toArray), ("del", (ek.map fun _ => (0 : Int)).toArray),
      ("out", ((rk ++ ek).map fun _ => (0 : Int)).toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 100000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      let keys := (e.state.arr "out").take (e.state.gv "m").toNat
      s!"[{line}] => {" ".intercalate ((e.state.gv "m" :: keys).map toString)} | spec: {sp}"
  | .done (.error _, _) => s!"[{line}] => FAULT | spec: no final state"
  | _ => s!"[{line}] => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase l ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.Assess
