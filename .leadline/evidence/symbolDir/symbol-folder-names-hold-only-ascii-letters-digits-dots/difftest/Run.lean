/-
The native-run check's encoding side for `symbolDir`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.SymbolDir

open LHL LHL.Interp

/-! ## Encoding

A string is a global array of its UTF-16 code units, with its length.

`symbol.replace(/[^A-Za-z0-9._-]/gu, '_')` replaces each code point outside
the class by one `_` (95).  With the `u` flag a code point is a surrogate pair
(a high surrogate `0xD800..0xDBFF` followed by a low one `0xDC00..0xDFFF`) or
any other single code unit, lone surrogates included.  The loop reads the code
unit `c = t[i]`: a unit in the class is copied and `i` moves by one; any other
unit writes 95, and `i` moves by two when `c` is a high surrogate followed by a
low one, by one otherwise.  The class holds only single units, so a pair is
never kept.  `j` counts the units written to `sd`; the procedure returns it.

The harness `main` maps `t` (length `n`) into `sd` and stores the length in
`m`. -/

/-- The class `[A-Za-z0-9._-]`: the units `symbolDir` keeps. -/
def Allowed (c : Int) : Prop :=
  (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 46 ∨ c = 95 ∨ c = 45

/-- `Allowed`, as the encoding's test. -/
def allowed (e : Expr) : BExpr :=
  ((e >=? 65) &&? (e <=? 90)) ||? ((e >=? 97) &&? (e <=? 122)) ||?
  ((e >=? 48) &&? (e <=? 57)) ||? (e ==? 46) ||? (e ==? 95) ||? (e ==? 45)

def symbolDir : Proc where
  params := ["n"]
  locals := ["i", "j", "c", "d"]
  body :=
    "i" ::= 0 ;; "j" ::= 0 ;;
    WHILE (V "i" <? V "n")
      ("c" ::= A "t" (V "i") ;;
        IF (allowed (V "c"))
          (A "sd" (V "j") ::= V "c" ;; "i" ::= V "i" + 1)
          (A "sd" (V "j") ::= 95 ;; "d" ::= 0 ;;
            WHEN ((V "c" >=? 55296) &&? (V "c" <=? 56319) &&? (V "i" + 1 <? V "n"))
              ("d" ::= A "t" (V "i" + 1)) ;;
            IF ((V "d" >=? 56320) &&? (V "d" <=? 57343)) ("i" ::= V "i" + 2) ("i" ::= V "i" + 1)) ;;
        "j" ::= V "j" + 1) ;;
    RETURN (V "j")

def main : Proc where
  params := []
  locals := ["x"]
  body :=
    "x" ::= CALL "symbolDir" [G "n"] ;;
    G "m" ::= V "x"

def prog : Program where
  ints := ["n", "m"]
  arrays := [("t", G "n"), ("sd", G "n")]
  procs := [("main", main), ("symbolDir", symbolDir)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Symbol folder names hold only ASCII letters, digits, dots, underscores
and hyphens".  `Assumes: the symbol is any string`.

`pre`: `n ≥ 0` and every code unit is in `0..65535` (any JavaScript string).
`post`: the folder name `sd[0..m)` has `0 ≤ m ≤ n` units, each in `A-Z`,
`a-z`, `0-9`, `.`, `_` or `-`. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧
    ∀ k : Nat, k < (σ.arr "t").length → 0 ≤ (σ.arr "t").getD k 0 ∧ (σ.arr "t").getD k 0 ≤ 65535
  post := fun σ e =>
    0 ≤ e.state.gv "m" ∧ e.state.gv "m" ≤ σ.gv "n" ∧
      ∀ k : Nat, k < (e.state.gv "m").toNat → Allowed ((e.state.arr "sd").getD k 0)

instance (c : Int) : Decidable (Allowed c) := by unfold Allowed; exact inferInstance
instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"
def units (xs : List Int) : String := ",".intercalate (xs.map toString)

/-- One case: the code units `ts`; `n` is their number. -/
def runCase (ts : List Int) : String :=
  let gvals : List (GVar × Int) := [("n", ts.length)]
  let contents : List (GAVar × Array Int) := [("t", ts.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 20000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      let sd := (e.state.arr "sd").take (e.state.gv "m").toNat
      s!"{fmt ts} => sd={units sd} | spec: {sp}"
  | .done (.error _, _) => s!"{fmt ts} => FAULT | spec: no final state"
  | _ => s!"{fmt ts} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.SymbolDir
