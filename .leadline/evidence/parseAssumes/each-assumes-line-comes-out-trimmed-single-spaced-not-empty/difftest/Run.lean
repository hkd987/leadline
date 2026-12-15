/-
The native-run check's encoding side for `parseAssumes`: `prog` and `spec`
repeated from `../Verify.lean`, run with the compiled interpreter over the file
named by `DIFFTEST_CASES`, which `driver.ts` writes: one line per case of
`cases.txt`, `<units>|<HAVOC values>`, the values being, for each line the code
keeps, the length and units of the text after the prefix and `normalize('NFC')`.
Not the checked file: `#eval` is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.ParseAssumes

open LHL LHL.Interp

/-! ## Encoding

A string is a global array of its UTF-16 code units, with its length.  The
description is `t` (length `n`).

`description.split(/\r?\n/u)` followed by `.map((line) => line.trim())`: the
scan in `parseAssumes` ends a line at each line feed (10) and at the end of
`t` (`unitAt` gives 10 at `i = n`).  A carriage return before a line feed stays
in the line here, where `split` drops it; `trim()` removes it either way, and
nothing below reads a line's end (next paragraph).

`.filter((line) => ASSUMES.test(line))` with `ASSUMES = /^assumes:\s*/iu`:
`lineStart` finds the first unit of the line that is not white space (`a`, the
start of the trimmed line), and `isAssumes` tests whether the eight units from
`a` are `assumes:` without regard to case.  Under the `i` and `u` flags those
units match `a`/`A`, `s`/`S`/`ſ` (U+017F), `u`/`U`, `m`/`M`, `e`/`E` and `:`
(checked over every code point with Node).  `\s*` matches the empty string, and
the eighth unit, `:`, is not white space, so the test on the trimmed line is the
same as this test on the untrimmed one from `a`.

`.map((line) => normalizeRuleText(line.replace(ASSUMES, '')))`, where
`normalizeRuleText(x)` is `x.normalize('NFC').replace(/\s+/gu, ' ').trim()`:
`normLine` does not encode `normalize('NFC')`.  Its result is any string: a
`HAVOC` length `len` and a `HAVOC` unit for each position, whatever the line
was.  Runs where that length exceeds `K` are cut (`STOP`); `K` is any size.
The rest of `normalizeRuleText` is as in its own proof: the first loop copies
the units into `tmp`, writing one 32 for the first unit of each maximal run of
white space (`isWs`: what `\s` matches and `trim()` removes), and the next two
loops skip white space at the front and back of `tmp[0..j)`.

`.filter((line) => line.length > 0)`: only a result `tmp[a..b)` with `b > a` is
kept.  It is copied to `out[m..m + b - a)`, and `st[cnt]`, `en[cnt]` hold its
start and end in `out`; `cnt` counts the results.  Runs whose output would pass
`out`'s size `N` are cut (`STOP`); `N` is any size.  `st` and `en` have `n + 1`
places, one per line at most. -/

/-- `\s` in a JavaScript regular expression, and what `String.prototype.trim` removes. -/
def isWs (e : Expr) : BExpr :=
  (e ==? 9) ||? (e ==? 10) ||? (e ==? 11) ||? (e ==? 12) ||? (e ==? 13) ||? (e ==? 32) ||?
  (e ==? 160) ||? (e ==? 5760) ||? ((e >=? 8192) &&? (e <=? 8202)) ||? (e ==? 8232) ||?
  (e ==? 8233) ||? (e ==? 8239) ||? (e ==? 8287) ||? (e ==? 12288) ||? (e ==? 65279)

/-- `s`, `S` and `ſ` (U+017F), which `/s/iu` matches. -/
def sLetter (e : Expr) : BExpr := (e ==? 115) ||? (e ==? 83) ||? (e ==? 383)

/-- `/^assumes:/iu` on the eight units `c0 … c7`. -/
def prefixOk (c0 c1 c2 c3 c4 c5 c6 c7 : Expr) : BExpr :=
  ((c0 ==? 97) ||? (c0 ==? 65)) &&? sLetter c1 &&? sLetter c2 &&?
    ((c3 ==? 117) ||? (c3 ==? 85)) &&? ((c4 ==? 109) ||? (c4 ==? 77)) &&?
    ((c5 ==? 101) ||? (c5 ==? 69)) &&? sLetter c6 &&? (c7 ==? 58)

/-- The unit `t[i]`, or a line feed at `i = n`. -/
def unitAt : Proc where
  params := ["i", "n"]
  locals := []
  body := IF (V "i" <? V "n") (RETURN (A "t" (V "i"))) (RETURN 10)

/-- The first unit of `t[a..e)` that is not white space, or `e`. -/
def lineStart : Proc where
  params := ["a", "e"]
  locals := ["c", "done"]
  body :=
    "done" ::= 0 ;;
    WHILE ((V "a" <? V "e") &&? (V "done" ==? 0))
      ("c" ::= A "t" (V "a") ;; IF (isWs (V "c")) ("a" ::= V "a" + 1) ("done" ::= 1)) ;;
    RETURN (V "a")

/-- Whether the trimmed line starting at `a` (and ending at most at `e`) starts with
`assumes:`: 1 or 0. -/
def isAssumes : Proc where
  params := ["a", "e"]
  locals := ["c0", "c1", "c2", "c3", "c4", "c5", "c6", "c7", "r"]
  body :=
    "r" ::= 0 ;;
    WHEN (V "e" - V "a" >=? 8)
      ("c0" ::= A "t" (V "a") ;; "c1" ::= A "t" (V "a" + 1) ;; "c2" ::= A "t" (V "a" + 2) ;;
        "c3" ::= A "t" (V "a" + 3) ;; "c4" ::= A "t" (V "a" + 4) ;; "c5" ::= A "t" (V "a" + 5) ;;
        "c6" ::= A "t" (V "a" + 6) ;; "c7" ::= A "t" (V "a" + 7) ;;
        WHEN (prefixOk (V "c0") (V "c1") (V "c2") (V "c3") (V "c4") (V "c5") (V "c6") (V "c7"))
          ("r" ::= 1)) ;;
    RETURN (V "r")

/-- `normalizeRuleText` of the line, on any result of `normalize('NFC')`, kept when not
empty. -/
def normLine : Proc where
  params := []
  locals := ["len", "i", "j", "run", "c", "a", "b", "done", "k"]
  body :=
    HAVOC "len" ;;
    WHEN ((V "len" <? 0) ||? (V "len" >? G "K")) STOP ;;
    "i" ::= 0 ;; "j" ::= 0 ;; "run" ::= 0 ;;
    WHILE (V "i" <? V "len")
      (HAVOC "c" ;;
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
    WHEN (V "b" >? V "a")
      (WHEN (G "m" + (V "b" - V "a") >? G "N") STOP ;;
        A "st" (G "cnt") ::= G "m" ;;
        "k" ::= 0 ;;
        WHILE (V "k" <? V "b" - V "a")
          (A "out" (G "m" + V "k") ::= A "tmp" (V "a" + V "k") ;; "k" ::= V "k" + 1) ;;
        G "m" ::= G "m" + (V "b" - V "a") ;;
        A "en" (G "cnt") ::= G "m" ;;
        G "cnt" ::= G "cnt" + 1)

/-- The line `t[ls..e)`: kept and normalized when it is an `Assumes:` line. -/
def endLine : Proc where
  params := ["ls", "e"]
  locals := ["a", "r"]
  body :=
    "a" ::= CALL "lineStart" [V "ls", V "e"] ;;
    "r" ::= CALL "isAssumes" [V "a", V "e"] ;;
    WHEN (V "r" ==? 1) (CALL "normLine" [])

/-- `parseAssumes` on `t[0..n)`: the result is `cnt` strings, the `j`-th being
`out[st[j]..en[j])`. -/
def parseAssumes : Proc where
  params := ["n"]
  locals := ["i", "ls", "c"]
  body :=
    G "m" ::= 0 ;; G "cnt" ::= 0 ;; "i" ::= 0 ;; "ls" ::= 0 ;;
    WHILE (V "i" <=? V "n")
      ("c" ::= CALL "unitAt" [V "i", V "n"] ;;
        WHEN (V "c" ==? 10) (CALL "endLine" [V "ls", V "i"] ;; "ls" ::= V "i" + 1) ;;
        "i" ::= V "i" + 1)

def main : Proc where
  params := []
  locals := []
  body := CALL "parseAssumes" [G "n"]

def prog : Program where
  ints := ["n", "K", "N", "m", "cnt"]
  arrays := [("t", G "n"), ("tmp", G "K"), ("out", G "N"), ("st", G "n" + 1), ("en", G "n" + 1)]
  procs := [("main", main), ("parseAssumes", parseAssumes), ("unitAt", unitAt),
    ("endLine", endLine), ("lineStart", lineStart), ("isAssumes", isAssumes),
    ("normLine", normLine)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Each Assumes line comes out trimmed, single-spaced and not empty".
`Assumes: the rule description is any string`.

`pre`: `n ≥ 0`, and the sizes `K` and `N` are at least 0; the code units are any
integers.  `post`: every result `out[st[j]..en[j])` with `j < cnt` is not empty
(`st[j] < en[j]`) and `Clean`: no white space at either end, and no white space
inside but single U+0020 spaces. -/

/-- The set `isWs` tests, as a proposition. -/
def IsWs (c : Int) : Prop :=
  c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 32 ∨ c = 160 ∨ c = 5760 ∨
    (8192 ≤ c ∧ c ≤ 8202) ∨ c = 8232 ∨ c = 8233 ∨ c = 8239 ∨ c = 8287 ∨ c = 12288 ∨ c = 65279

/-- `xs[s..e)` is trimmed and single-spaced: its first and last units are not white space,
the only white space in it is U+0020, and no two spaces touch. -/
def Clean (xs : List Int) (s e : Nat) : Prop :=
  (∀ k, k < e → s ≤ k → IsWs (xs[k]?.getD 0) → xs[k]?.getD 0 = 32) ∧
    (∀ k, k < e → s ≤ k → k + 1 < e → xs[k]?.getD 0 = 32 → xs[k + 1]?.getD 0 ≠ 32) ∧
    ¬ IsWs (xs[s]?.getD 0) ∧ ¬ IsWs (xs[e - 1]?.getD 0)

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧ 0 ≤ σ.gv "K" ∧ 0 ≤ σ.gv "N"
  post := fun _ e =>
    0 ≤ e.state.gv "cnt" ∧
      ∀ j, j < (e.state.gv "cnt").toNat →
        0 ≤ (e.state.arr "st")[j]?.getD 0 ∧
          (e.state.arr "st")[j]?.getD 0 < (e.state.arr "en")[j]?.getD 0 ∧
          Clean (e.state.arr "out") ((e.state.arr "st")[j]?.getD 0).toNat
            ((e.state.arr "en")[j]?.getD 0).toNat

set_option synthInstance.maxSize 100000

instance (c : Int) : Decidable (IsWs c) := by unfold IsWs; exact inferInstance
instance (xs : List Int) (s e : Nat) : Decidable (Clean xs s e) := by
  unfold Clean; exact inferInstance
instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def units (xs : List Int) : String := ",".intercalate (xs.map toString)

/-- The result strings: `out[st[j]..en[j])` for `j < cnt`. -/
def lines (e : Exit) : List (List Int) :=
  (List.range (e.state.gv "cnt").toNat).map fun j =>
    let s := ((e.state.arr "st")[j]?.getD 0).toNat
    let f := ((e.state.arr "en")[j]?.getD 0).toNat
    ((e.state.arr "out").drop s).take (f - s)

/-- One case: `key` echoes the case of `cases.txt`; `ts` are its units and `hs` the HAVOC
values. `K` and `N` are the number of HAVOC values, enough for every line and for the output. -/
def runCase (key : String) (ts hs : List Int) : String :=
  let gvals : List (GVar × Int) := [("n", ts.length), ("K", hs.length), ("N", hs.length)]
  let contents : List (GAVar × Array Int) := [("t", ts.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 1000000 gvals contents hs with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      s!"[{key}] => lines={";".intercalate ((lines e).map units)} | spec: {sp}"
  | .done (.error _, _) => s!"[{key}] => FAULT | spec: no final state"
  | _ => s!"[{key}] => NOFUEL | spec: no final state"

def ints (s : String) : List Int := (s.splitOn " ").filterMap String.toInt?

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "lean-cases.txt")
  for l in (s.splitOn "\n").dropLast do
    match l.splitOn "|" with
    | [key, hs] => IO.println (runCase key (ints key) (ints hs))
    | _ => IO.println s!"[{l}] => BADCASE | spec: no final state"

#eval runAll

end Leadline.ParseAssumes
