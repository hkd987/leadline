/-
The native-run check's encoding side for `slugify` and `isRuleId`: `prog` and
`spec` repeated from `../Verify.lean`, run with the compiled interpreter over
the file named by `DIFFTEST_CASES`, which `driver.ts` writes: one line per case
of `cases.txt`, `<units>|<units after normalize('NFKD'), removing \p{M} and
toLowerCase()>`.  Not the checked file: `#eval` is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.Slugify

open LHL LHL.Interp

/-! ## Encoding

A string is a global array of its UTF-16 code units, with its length.

`text.normalize('NFKD').replace(/\p{M}/gu, '').toLowerCase()` is not encoded:
`t` (length `n`) stands for the code units that chain returns, and `pre`
admits any code units, so whatever those three steps return is among the
inputs.

`split(/[^a-z0-9]+/u)` followed by `filter((w) => w.length > 0)` gives the
maximal runs of `[a-z0-9]` units (`alnum`), in order.  No surrogate is in
`[a-z0-9]`, so code units and code points give the same runs.  `slugify` scans
`t` twice, with `i` running to `n` inclusive: `unitAt` reads `t[i]`, and 0 at
`i = n`, which is not in `[a-z0-9]` and ends the last word.  A word is `t[s..i)`.

The first scan counts the words that are not stop words (`nk`, the length of
`kept`).  `isStop` compares a word with the twelve entries of `STOP_WORDS`
(`a`, `an`, `and`, `are`, `be`, `is`, `it`, `its`, `of`, `or`, `the`, `to`) by
length and units.  The second scan walks `chosen`: every word when `nk = 0`,
otherwise the words that are not stop words, in order.  For each, `append`
computes `next.length` (the word alone when the slug is empty, else the slug,
a hyphen and the word), returns 1 (`break`) when it exceeds 64
(`MAX_SLUG_LENGTH`), and otherwise writes a hyphen (45) when the slug is not
empty and calls `copy`, which copies the word.  The slug is `o[0..m)`; `o` has
64 units.  An empty slug becomes `rule` (114, 117, 108, 101).

`isRuleId` reads `o[0..m)`.  `/^[a-z0-9]+(-[a-z0-9]+)*$/u.test(id)` is an
automaton: `st` is 1 after a letter or digit and 0 at the start and after a
hyphen; a hyphen with `st = 0`, or any unit other than a letter, a digit or a
hyphen, returns 0 (no match); at the end the match needs `st = 1`.  Then
`id.length <= MAX_SLUG_LENGTH`.  1 is `true`, 0 is `false`.

The harness `main` calls `slugify` on `t`, then `isRuleId` on the slug, and
keeps its answer in `ok`. -/

/-- `[a-z0-9]`. -/
def alnum (e : Expr) : BExpr := ((e >=? 48) &&? (e <=? 57)) ||? ((e >=? 97) &&? (e <=? 122))

/-- `STOP_WORDS.has(w)` for a word of `len` units whose first units are `a`, `b`, `c`. -/
def stopWord (len a b c : Expr) : BExpr :=
  ((len ==? 1) &&? (a ==? 97)) ||?
  ((len ==? 2) &&? (((a ==? 97) &&? (b ==? 110)) ||? ((a ==? 98) &&? (b ==? 101)) ||?
    ((a ==? 105) &&? ((b ==? 115) ||? (b ==? 116))) ||?
    ((a ==? 111) &&? ((b ==? 102) ||? (b ==? 114))) ||? ((a ==? 116) &&? (b ==? 111)))) ||?
  ((len ==? 3) &&? (((a ==? 97) &&? (b ==? 110) &&? (c ==? 100)) ||?
    ((a ==? 97) &&? (b ==? 114) &&? (c ==? 101)) ||? ((a ==? 105) &&? (b ==? 116) &&? (c ==? 115)) ||?
    ((a ==? 116) &&? (b ==? 104) &&? (c ==? 101))))

/-- The unit `t[i]`, or 0 at `i = n`. -/
def unitAt : Proc where
  params := ["i", "n"]
  locals := []
  body := IF (V "i" <? V "n") (RETURN (A "t" (V "i"))) (RETURN 0)

/-- Whether the word `t[s..s+len)` is a stop word: 1 or 0. -/
def isStop : Proc where
  params := ["s", "len"]
  locals := ["a", "b", "c", "r"]
  body :=
    "a" ::= A "t" (V "s") ;; "b" ::= 0 ;; "c" ::= 0 ;;
    WHEN (V "len" >=? 2) ("b" ::= A "t" (V "s" + 1)) ;;
    WHEN (V "len" >=? 3) ("c" ::= A "t" (V "s" + 2)) ;;
    "r" ::= 0 ;;
    WHEN (stopWord (V "len") (V "a") (V "b") (V "c")) ("r" ::= 1) ;;
    RETURN (V "r")

/-- Copy the word `t[s..s+len)` to the end of the slug `o[0..m)`. -/
def copy : Proc where
  params := ["s", "len"]
  locals := ["k"]
  body :=
    "k" ::= 0 ;;
    WHILE (V "k" <? V "len")
      (A "o" (G "m") ::= A "t" (V "s" + V "k") ;; G "m" ::= G "m" + 1 ;; "k" ::= V "k" + 1)

/-- One turn of the `for` loop over `chosen`: 1 when it breaks. -/
def append : Proc where
  params := ["s", "len"]
  locals := ["next"]
  body :=
    "next" ::= G "m" + 1 + V "len" ;;
    WHEN (G "m" ==? 0) ("next" ::= V "len") ;;
    WHEN (V "next" >? 64) (RETURN 1) ;;
    WHEN (G "m" >? 0) (A "o" (G "m") ::= 45 ;; G "m" ::= G "m" + 1) ;;
    CALL "copy" [V "s", V "len"] ;;
    RETURN 0

/-- `slugify` on the units `t[0..n)`: the slug is `o[0..m)`, and `m` is returned. -/
def slugify : Proc where
  params := ["n"]
  locals := ["i", "s", "inw", "c", "r", "nk", "done"]
  body :=
    "nk" ::= 0 ;; "i" ::= 0 ;; "s" ::= 0 ;; "inw" ::= 0 ;;
    WHILE (V "i" <=? V "n")
      ("c" ::= CALL "unitAt" [V "i", V "n"] ;;
        IF (alnum (V "c"))
          (WHEN (V "inw" ==? 0) ("s" ::= V "i") ;; "inw" ::= 1)
          (WHEN (V "inw" ==? 1)
            ("r" ::= CALL "isStop" [V "s", V "i" - V "s"] ;;
              WHEN (V "r" ==? 0) ("nk" ::= V "nk" + 1)) ;;
            "inw" ::= 0) ;;
        "i" ::= V "i" + 1) ;;
    G "m" ::= 0 ;; "done" ::= 0 ;; "i" ::= 0 ;; "s" ::= 0 ;; "inw" ::= 0 ;;
    WHILE ((V "i" <=? V "n") &&? (V "done" ==? 0))
      ("c" ::= CALL "unitAt" [V "i", V "n"] ;;
        IF (alnum (V "c"))
          (WHEN (V "inw" ==? 0) ("s" ::= V "i") ;; "inw" ::= 1)
          (WHEN (V "inw" ==? 1)
            ("r" ::= CALL "isStop" [V "s", V "i" - V "s"] ;;
              WHEN ((V "nk" ==? 0) ||? (V "r" ==? 0))
                ("done" ::= CALL "append" [V "s", V "i" - V "s"])) ;;
            "inw" ::= 0) ;;
        "i" ::= V "i" + 1) ;;
    WHEN (G "m" ==? 0)
      (A "o" 0 ::= 114 ;; A "o" 1 ::= 117 ;; A "o" 2 ::= 108 ;; A "o" 3 ::= 101 ;; G "m" ::= 4) ;;
    RETURN (G "m")

/-- `isRuleId` on `o[0..m)`: 1 or 0. -/
def isRuleId : Proc where
  params := ["m"]
  locals := ["i", "st", "c"]
  body :=
    "i" ::= 0 ;; "st" ::= 0 ;;
    WHILE (V "i" <? V "m")
      ("c" ::= A "o" (V "i") ;;
        IF (alnum (V "c")) ("st" ::= 1)
          (IF ((V "c" ==? 45) &&? (V "st" ==? 1)) ("st" ::= 0) (RETURN 0)) ;;
        "i" ::= V "i" + 1) ;;
    IF ((V "st" ==? 1) &&? (V "m" <=? 64)) (RETURN 1) (RETURN 0)

def main : Proc where
  params := []
  locals := ["x", "ok"]
  body :=
    "x" ::= CALL "slugify" [G "n"] ;;
    "ok" ::= CALL "isRuleId" [G "m"] ;;
    G "ok" ::= V "ok"

def prog : Program where
  ints := ["n", "m", "ok"]
  arrays := [("t", G "n"), ("o", 64)]
  procs := [("main", main), ("slugify", slugify), ("unitAt", unitAt), ("isStop", isStop),
    ("append", append), ("copy", copy), ("isRuleId", isRuleId)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Every slug is a valid rule id".  `Assumes: the text is any Unicode
string`.

`pre`: `n ≥ 0`; the code units are any integers.  `post`: the slug `o[0..m)`
matches `^[a-z0-9]+(-[a-z0-9]+)*$` and has at most 64 units (`RuleId`), and
`isRuleId` returns `true` on it. -/

/-- `[a-z0-9]`. -/
def IsAlnum (c : Int) : Prop := (48 ≤ c ∧ c ≤ 57) ∨ (97 ≤ c ∧ c ≤ 122)

/-- `xs[0..m)` matches `^[a-z0-9]+(-[a-z0-9]+)*$` and `m ≤ 64`: letters, digits and
hyphens, a letter or digit at each end, and no two hyphens side by side. -/
def RuleId (xs : List Int) (m : Nat) : Prop :=
  0 < m ∧ m ≤ 64 ∧ (∀ k, k < m → IsAlnum (xs[k]?.getD 0) ∨ xs[k]?.getD 0 = 45) ∧
    IsAlnum (xs[0]?.getD 0) ∧ IsAlnum (xs[m - 1]?.getD 0) ∧
    (∀ k, k < m → k + 1 < m → xs[k]?.getD 0 = 45 → xs[k + 1]?.getD 0 ≠ 45)

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun _ e =>
    0 ≤ e.state.gv "m" ∧ RuleId (e.state.arr "o") (e.state.gv "m").toNat ∧ e.state.gv "ok" = 1

instance (c : Int) : Decidable (IsAlnum c) := by unfold IsAlnum; exact inferInstance
instance (xs : List Int) (m : Nat) : Decidable (RuleId xs m) := by unfold RuleId; exact inferInstance
instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def units (xs : List Int) : String := ",".intercalate (xs.map toString)

/-- One case: `key` echoes the case of `cases.txt`; `ts` are the units the encoding reads. -/
def runCase (key : String) (ts : List Int) : String :=
  let gvals : List (GVar × Int) := [("n", ts.length)]
  let contents : List (GAVar × Array Int) := [("t", ts.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 200000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      let slug := (e.state.arr "o").take (e.state.gv "m").toNat
      let ok := if e.state.gv "ok" = 1 then "true" else if e.state.gv "ok" = 0 then "false" else "?"
      s!"[{key}] => slug={units slug} ok={ok} | spec: {sp}"
  | .done (.error _, _) => s!"[{key}] => FAULT | spec: no final state"
  | _ => s!"[{key}] => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "lean-cases.txt")
  for l in (s.splitOn "\n").dropLast do
    match l.splitOn "|" with
    | [key, us] => IO.println (runCase key ((us.splitOn " ").filterMap String.toInt?))
    | _ => IO.println s!"[{l}] => BADCASE | spec: no final state"

#eval runAll

end Leadline.Slugify
