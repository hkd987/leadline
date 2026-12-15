/-
The native-run check's encoding side for `runName` and `parseRunName`: `prog` and
`spec` repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.RunName

open LHL LHL.Interp

/-! ## Encoding

A string is a global array of its UTF-16 code units, with its length.

`runName(symbol, ruleId)` is `${symbolDir(symbol)}--${ruleId}`.  `symbolDir` is
encoded as in the run for its own rule: the loop reads the code unit `c = t[i]`;
a unit in `[A-Za-z0-9._-]` is copied and `i` moves by one; any other unit writes
`_` (95), and `i` moves by two when `c` is a high surrogate followed by a low one
(one code point under the `u` flag), by one otherwise.  It writes `sd` and returns
its length `s`.  The run name is built in `nm`: `sd[0..s)`, then `--` (45, 45),
then the rule id `r[0..nr)`; its length is `L = s + 2 + nr`.

`parseRunName(name)` takes `at = name.lastIndexOf('--')`: the loop tries `i` from
`L - 2` down to `0` and stops at the first `i` with `nm[i] = nm[i + 1] = 45`
(`at` stays `-1` when there is none).  When `at ≤ 0` or `at + 2 ≥ L` the result
is `undefined` (`ok = 0`); otherwise it is `ok = 1` with the symbol folder
`name.slice(0, at)`, the units `nm[0..at)`, and the rule id `name.slice(at + 2)`,
the units `nm[at + 2..L)`.  The slices are not copied: the encoding returns
their bounds.

The harness `main` makes the run name of the symbol `t` (length `n`) and the rule
id `r` (length `nr`), parses it, and stores `m = s`, `ok`, `pos = at` and
`len = L`. -/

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
  locals := ["s", "k", "L", "at", "i", "a", "b"]
  body :=
    "s" ::= CALL "symbolDir" [G "n"] ;;
    "k" ::= 0 ;;
    WHILE (V "k" <? V "s") (A "nm" (V "k") ::= A "sd" (V "k") ;; "k" ::= V "k" + 1) ;;
    A "nm" (V "s") ::= 45 ;; A "nm" (V "s" + 1) ::= 45 ;;
    "k" ::= 0 ;;
    WHILE (V "k" <? G "nr") (A "nm" (V "s" + 2 + V "k") ::= A "r" (V "k") ;; "k" ::= V "k" + 1) ;;
    "L" ::= V "s" + 2 + G "nr" ;;
    "at" ::= -1 ;; "i" ::= V "L" - 2 ;;
    WHILE ((V "i" >=? 0) &&? (V "at" ==? -1))
      ("a" ::= A "nm" (V "i") ;; "b" ::= A "nm" (V "i" + 1) ;;
        IF ((V "a" ==? 45) &&? (V "b" ==? 45)) ("at" ::= V "i") ("i" ::= V "i" - 1)) ;;
    IF ((V "at" <=? 0) ||? (V "at" + 2 >=? V "L")) (G "ok" ::= 0) (G "ok" ::= 1) ;;
    G "m" ::= V "s" ;; G "pos" ::= V "at" ;; G "len" ::= V "L"

def prog : Program where
  ints := ["n", "nr", "m", "ok", "pos", "len"]
  arrays := [("t", G "n"), ("sd", G "n"), ("r", G "nr"), ("nm", G "n" + G "nr" + 2)]
  procs := [("main", main), ("symbolDir", symbolDir)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Parsing a run name gives back its symbol folder and rule id".
`Assumes: the symbol is not empty`; `Assumes: the rule id is lowercase ASCII
words joined by single hyphens`.

`pre`: `n ≥ 1` and every unit of the symbol is in `0..65535` (a non-empty
string); the rule id is `[a-z0-9]+(-[a-z0-9]+)*`.  `post`: the parse succeeds
(`ok = 1`); its symbol folder `nm[0..pos)` has the length `m` of `symbolDir`'s
result and the same units as `sd[0..m)`; its rule id `nm[pos + 2..len)` has the
length `nr` and the units of `r`. -/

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
  pre := fun σ => 1 ≤ σ.gv "n" ∧
    (∀ k : Nat, k < (σ.arr "t").length → 0 ≤ (σ.arr "t").getD k 0 ∧ (σ.arr "t").getD k 0 ≤ 65535) ∧
    RuleId (σ.arr "r") (σ.gv "nr")
  post := fun _ e =>
    e.state.gv "ok" = 1 ∧ e.state.gv "pos" = e.state.gv "m" ∧
      e.state.gv "len" = e.state.gv "pos" + 2 + e.state.gv "nr" ∧
      (∀ k : Nat, k < (e.state.gv "pos").toNat →
        (e.state.arr "nm").getD k 0 = (e.state.arr "sd").getD k 0) ∧
      ∀ k : Nat, k < (e.state.gv "nr").toNat →
        (e.state.arr "nm").getD ((e.state.gv "pos").toNat + 2 + k) 0 = (e.state.arr "r").getD k 0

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
      let nm := e.state.arr "nm"
      let len := (e.state.gv "len").toNat
      let pos := (e.state.gv "pos").toNat
      let parsed := if e.state.gv "ok" = 1 then
          s!"dir={units (nm.take pos)} id={units ((nm.take len).drop (pos + 2))}"
        else "parsed=none"
      s!"{key} => name={units (nm.take len)} {parsed} | spec: {sp}"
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

end Leadline.RunName
