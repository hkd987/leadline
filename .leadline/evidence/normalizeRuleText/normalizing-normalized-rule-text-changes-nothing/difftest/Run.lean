/-
The native-run check's encoding side for `normalizeRuleText`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.NormalizeRuleText

open LHL LHL.Interp

/-! ## Encoding

A string is a global array of its UTF-16 code units, with its length.

`text.normalize('NFC')` is not encoded: the procedure starts from the code
units it is given.  For the first call the input array stands for the text
after NFC normalization; for the second call the input is the first call's
result, which NFC leaves unchanged (the argument is in `LEDGER.md`).

`replace(/\s+/gu, ' ')` replaces each maximal run of white space by one space
(32): the first loop copies the code units into `tmp`, writing one 32 for the
first unit of a run (`run` is 1 inside a run) and nothing for the rest.
`isWs` is the set `\s` matches and `trim` removes: WhiteSpace (TAB, VT, FF,
ZWNBSP and the Zs category) and LineTerminator (LF, CR, LS, PS); all are
single code units, and no surrogate is white space, so code units and code
points agree here.  `trim()` drops white space at both ends: the second loop
moves `a` past the leading units, the third moves `b` back over the trailing
ones, and the last copies `tmp[a..b)` to the output array and returns its
length `b - a`.

The harness `main` normalizes `t` (length `n`) into `u` (length `m1`), then
normalizes `u` into `w` (length `m2`).  `normA` and `normB` are the same body
on those arrays. -/

/-- `\s` in a JavaScript regular expression, and what `String.prototype.trim` removes. -/
def isWs (e : Expr) : BExpr :=
  (e ==? 9) ||? (e ==? 10) ||? (e ==? 11) ||? (e ==? 12) ||? (e ==? 13) ||? (e ==? 32) ||?
  (e ==? 160) ||? (e ==? 5760) ||? ((e >=? 8192) &&? (e <=? 8202)) ||? (e ==? 8232) ||?
  (e ==? 8233) ||? (e ==? 8239) ||? (e ==? 8287) ||? (e ==? 12288) ||? (e ==? 65279)

/-- `normalizeRuleText` reading the array `inp` (length `n`) and writing `out`. -/
def body (inp out : GAVar) : Cmd :=
  "i" ::= 0 ;; "j" ::= 0 ;; "run" ::= 0 ;;
  WHILE (V "i" <? V "n")
    ("c" ::= A inp (V "i") ;;
      IF (isWs (V "c"))
        (WHEN (V "run" ==? 0) (A "tmp" (V "j") ::= 32 ;; "j" ::= V "j" + 1) ;; "run" ::= 1)
        (A "tmp" (V "j") ::= V "c" ;; "j" ::= V "j" + 1 ;; "run" ::= 0) ;;
      "i" ::= V "i" + 1) ;;
  "a" ::= 0 ;; "done" ::= 0 ;;
  WHILE (V "a" <? V "j" &&? V "done" ==? 0)
    ("c" ::= A "tmp" (V "a") ;;
      IF (isWs (V "c")) ("a" ::= V "a" + 1) ("done" ::= 1)) ;;
  "b" ::= V "j" ;; "done" ::= 0 ;;
  WHILE (V "b" >? V "a" &&? V "done" ==? 0)
    ("c" ::= A "tmp" (V "b" - 1) ;;
      IF (isWs (V "c")) ("b" ::= V "b" - 1) ("done" ::= 1)) ;;
  "k" ::= 0 ;;
  WHILE (V "k" <? V "b" - V "a")
    (A out (V "k") ::= A "tmp" (V "a" + V "k") ;; "k" ::= V "k" + 1) ;;
  RETURN (V "b" - V "a")

def normA : Proc where
  params := ["n"]
  locals := ["i", "j", "run", "c", "a", "b", "done", "k"]
  body := body "t" "u"

def normB : Proc where
  params := ["n"]
  locals := ["i", "j", "run", "c", "a", "b", "done", "k"]
  body := body "u" "w"

def main : Proc where
  params := []
  locals := ["m"]
  body :=
    "m" ::= CALL "normA" [G "n"] ;;
    G "m1" ::= V "m" ;;
    "m" ::= CALL "normB" [G "m1"] ;;
    G "m2" ::= V "m"

def prog : Program where
  ints := ["n", "m1", "m2"]
  arrays := [("t", G "n"), ("tmp", G "n"), ("u", G "n"), ("w", G "n")]
  procs := [("main", main), ("normA", normA), ("normB", normB)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Normalizing normalized rule text changes nothing".
`Assumes: the text is any Unicode string`; `Assumes: String.prototype.normalize
follows Unicode NFC, which leaves normalized text unchanged`.

`pre`: `n ≥ 0`; the code units are any integers.  `post`: normalizing the
result `u` again gives `w` of the same length with the same code units. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun _ e =>
    e.state.gv "m2" = e.state.gv "m1" ∧ 0 ≤ e.state.gv "m1" ∧
      ∀ k : Nat, k < (e.state.gv "m1").toNat →
        (e.state.arr "w").getD k 0 = (e.state.arr "u").getD k 0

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
      let u := (e.state.arr "u").take (e.state.gv "m1").toNat
      let w := (e.state.arr "w").take (e.state.gv "m2").toNat
      s!"{fmt ts} => u={units u} w={units w} | spec: {sp}"
  | .done (.error _, _) => s!"{fmt ts} => FAULT | spec: no final state"
  | _ => s!"{fmt ts} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.NormalizeRuleText
