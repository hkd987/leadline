/-
The native-run check's encoding side for `evidencePath`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.EvidencePath

open LHL LHL.Interp

/-! ## Encoding

A string is a global array of its UTF-16 code units, with its length.

`evidencePath(symbol, ruleId)` is the template literal
`${EVIDENCE_DIR}/${symbolDir(symbol)}/${ruleId}` with `EVIDENCE_DIR` the constant
`.leadline/evidence`.  `symbolDir` is encoded as in the run for its own rule: the
loop reads the code unit `c = t[i]`; a unit in `[A-Za-z0-9._-]` is copied and `i`
moves by one; any other unit writes `_` (95), and `i` moves by two when `c` is a
high surrogate followed by a low one (one code point under the `u` flag), by one
otherwise.  It writes `sd` and returns its length.

The harness `main` is the body of `evidencePath` on the globals: the symbol `t`
(length `n`) and the rule id `r` (length `nr`).  It calls `symbolDir` (length
`s`), writes the 19 units of `.leadline/evidence/` to `p[0..19)`, copies
`sd[0..s)` to `p[19..19+s)`, writes `/` (47) at `p[19+s]`, copies `r[0..nr)` to
`p[20+s..)`, and stores the path's length `20 + s + nr` in `m`. -/

/-- The class `[A-Za-z0-9._-]`: the units `symbolDir` keeps. -/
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
  locals := ["s", "k"]
  body :=
    "s" ::= CALL "symbolDir" [G "n"] ;;
    A "p" 0 ::= 46 ;; A "p" 1 ::= 108 ;; A "p" 2 ::= 101 ;; A "p" 3 ::= 97 ;; A "p" 4 ::= 100 ;;
    A "p" 5 ::= 108 ;; A "p" 6 ::= 105 ;; A "p" 7 ::= 110 ;; A "p" 8 ::= 101 ;; A "p" 9 ::= 47 ;;
    A "p" 10 ::= 101 ;; A "p" 11 ::= 118 ;; A "p" 12 ::= 105 ;; A "p" 13 ::= 100 ;; A "p" 14 ::= 101 ;;
    A "p" 15 ::= 110 ;; A "p" 16 ::= 99 ;; A "p" 17 ::= 101 ;; A "p" 18 ::= 47 ;;
    "k" ::= 0 ;;
    WHILE (V "k" <? V "s") (A "p" (19 + V "k") ::= A "sd" (V "k") ;; "k" ::= V "k" + 1) ;;
    A "p" (19 + V "s") ::= 47 ;;
    "k" ::= 0 ;;
    WHILE (V "k" <? G "nr") (A "p" (20 + V "s" + V "k") ::= A "r" (V "k") ;; "k" ::= V "k" + 1) ;;
    G "m" ::= 20 + V "s" + G "nr"

def prog : Program where
  ints := ["n", "nr", "m"]
  arrays := [("t", G "n"), ("sd", G "n"), ("r", G "nr"), ("p", G "n" + G "nr" + 20)]
  procs := [("main", main), ("symbolDir", symbolDir)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Evidence paths lie in the evidence folder and end with the rule id".
`Assumes: the symbol is not ".."`; `Assumes: the rule id is lowercase ASCII
words joined by single hyphens`.

`pre`: `n ≥ 0` and every unit of the symbol is in `0..65535` (a string); the
symbol is not `..`; the rule id is `[a-z0-9]+(-[a-z0-9]+)*`.  `post`: the path
`p[0..m)` is `.leadline/evidence/`, then a folder name `d` of `ms = m - 20 - nr ≥ 0`
units, each in `[A-Za-z0-9._-]` (so no `/`), that is not `..`, then `/`, then
the rule id, whose units are neither `/` nor `.`.  The path's segments after
`.leadline/evidence` are `d` and the rule id: neither is `..` and neither holds
a `/`, so the path names a place inside the evidence folder, and it ends with
the rule id. -/

/-- `.leadline/evidence/`: `EVIDENCE_DIR` and the `/` after it. -/
def evidenceDir : List Int :=
  [46, 108, 101, 97, 100, 108, 105, 110, 101, 47, 101, 118, 105, 100, 101, 110, 99, 101, 47]

/-- The class `[A-Za-z0-9._-]`, as a proposition. -/
def Allowed (c : Int) : Prop :=
  (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 46 ∨ c = 95 ∨ c = 45

/-- `r[0..nr)` matches `^[a-z0-9]+(-[a-z0-9]+)*$`: lowercase ASCII words joined by
single hyphens. -/
def RuleId (r : List Int) (nr : Int) : Prop :=
  1 ≤ nr ∧
    (∀ k : Nat, k < nr.toNat →
      (97 ≤ r.getD k 0 ∧ r.getD k 0 ≤ 122) ∨ (48 ≤ r.getD k 0 ∧ r.getD k 0 ≤ 57) ∨ r.getD k 0 = 45) ∧
    r.getD 0 0 ≠ 45 ∧ r.getD (nr.toNat - 1) 0 ≠ 45 ∧
    ∀ k : Nat, k + 1 < nr.toNat → ¬ (r.getD k 0 = 45 ∧ r.getD (k + 1) 0 = 45)

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧
    (∀ k : Nat, k < (σ.arr "t").length → 0 ≤ (σ.arr "t").getD k 0 ∧ (σ.arr "t").getD k 0 ≤ 65535) ∧
    ¬ (σ.gv "n" = 2 ∧ (σ.arr "t").getD 0 0 = 46 ∧ (σ.arr "t").getD 1 0 = 46) ∧
    RuleId (σ.arr "r") (σ.gv "nr")
  post := fun _ e =>
    0 ≤ e.state.gv "m" - 20 - e.state.gv "nr" ∧
      (∀ k : Nat, k < 19 → (e.state.arr "p").getD k 0 = evidenceDir.getD k 0) ∧
      (∀ k : Nat, k < (e.state.gv "m" - 20 - e.state.gv "nr").toNat →
        Allowed ((e.state.arr "p").getD (19 + k) 0)) ∧
      ¬ (e.state.gv "m" - 20 - e.state.gv "nr" = 2 ∧
        (e.state.arr "p").getD 19 0 = 46 ∧ (e.state.arr "p").getD 20 0 = 46) ∧
      (e.state.arr "p").getD (19 + (e.state.gv "m" - 20 - e.state.gv "nr").toNat) 0 = 47 ∧
      ∀ k : Nat, k < (e.state.gv "nr").toNat →
        (e.state.arr "p").getD (20 + (e.state.gv "m" - 20 - e.state.gv "nr").toNat + k) 0 =
            (e.state.arr "r").getD k 0 ∧
          (e.state.arr "p").getD (20 + (e.state.gv "m" - 20 - e.state.gv "nr").toNat + k) 0 ≠ 47 ∧
          (e.state.arr "p").getD (20 + (e.state.gv "m" - 20 - e.state.gv "nr").toNat + k) 0 ≠ 46

instance (c : Int) : Decidable (Allowed c) := by unfold Allowed; exact inferInstance
instance (r : List Int) (nr : Int) : Decidable (RuleId r nr) := by
  unfold RuleId
  have e : (∀ k : Nat, k + 1 < nr.toNat → ¬ (r.getD k 0 = 45 ∧ r.getD (k + 1) 0 = 45)) ↔
      (∀ k : Nat, k < nr.toNat → k + 1 < nr.toNat → ¬ (r.getD k 0 = 45 ∧ r.getD (k + 1) 0 = 45)) :=
    ⟨fun h k _ hk => h k hk, fun h k hk => h k (by omega) hk⟩
  rw [e]; exact inferInstance
instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := " ".intercalate (xs.map toString)
def units (xs : List Int) : String := ",".intercalate (xs.map toString)

/-- One case: the symbol `ts` and the rule id `rs`. -/
def runCase (ts rs : List Int) : String :=
  let gvals : List (GVar × Int) := [("n", ts.length), ("nr", rs.length)]
  let contents : List (GAVar × Array Int) := [("t", ts.toArray), ("r", rs.toArray)]
  let σ := (entryState prog gvals contents).toState
  let key := s!"[{fmt ts} ; {fmt rs}]"
  match prog.exec 20000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      let p := (e.state.arr "p").take (e.state.gv "m").toNat
      s!"{key} => p={units p} | spec: {sp}"
  | .done (.error _, _) => s!"{key} => FAULT | spec: no final state"
  | _ => s!"{key} => NOFUEL | spec: no final state"

def parse (part : String) : List Int := (part.splitOn " ").filterMap String.toInt?

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      match l.splitOn " ; " with
      | [a, b] => IO.println (runCase (parse a) (parse b))
      | _ => IO.println s!"[{l}] => BADCASE"

#eval runAll

end Leadline.EvidencePath
