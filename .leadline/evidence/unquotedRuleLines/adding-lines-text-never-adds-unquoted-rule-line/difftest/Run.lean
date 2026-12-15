/-
The native-run check's encoding side for `unquotedRuleLines`: `prog` and `spec`
repeated from `../Verify.lean`, run with the compiled interpreter over the file
named by `DIFFTEST_CASES`, which `driver.ts` writes: one line per case of
`cases.txt`, `<case>|<n>|<longer text>|<candidates>|<kinds>|<rests>`, the last two
the entry of the line that ends at each place.  Not the checked file: `#eval` is
allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.UnquotedRuleLines

open LHL LHL.Interp

/-! ## Encoding

A string is a global array of its UTF-16 code units, with its length.  The
harness compares two calls: `unquotedRuleLines(text, rule)` and
`unquotedRuleLines(text + '\n' + more, rule)`.  The longer text is `u` (length
`nu`); the shorter is `u[0..n)`, and `pre` puts the line feed (10) at `u[n]`.

The candidate lines, `` [`Rule: ${rule.text}`, ...rule.assumes.map((a) => `Assumes: ${a}`)] ``,
are `nc` strings: candidate 0 is `Rule: ` followed by `cp[co[0]..co[0] + cl[0])`,
and each candidate `c > 0` is `Assumes: ` followed by `cp[co[c]..co[c] + cl[c])`.

`text.split(/\r?\n/u)`: a line ends at each line feed and at the end of the
text; `unitAt` reads `u[i]`, and 10 at `i = len`, the end of the text read.

`normalizeRuleText(raw)`, then `QUOTED_LINE.exec(line)` and the entry
`` `${prefix[1] === undefined ? 'Assumes' : 'Rule'}: ${line.slice(prefix[0].length)}` ``
are not encoded: the entry of the line that ends at `e` is any value, read from
the arrays `qk`, `qo` and `ql`: `qk[e]` is 1 for `Rule`, 0 for `Assumes` and
anything else for no entry (`exec` returned `null`), and the text after the
prefix is `qp[qo[e]..qo[e] + ql[e])`.  Both calls read the same entry for a line
that ends at the same place: below `n` the two texts are the same, and the
shorter text's last line, which ends at `n`, ends at the line feed `u[n]` in the
longer one, where `split` drops a carriage return before it.

`new Set(...)` and `.filter((line) => !quoted.has(line))`: `isQuoted(c, len)`
scans the lines of `u[0..len)` and returns 1 when the entry of one of them is
candidate `c`: the same kind, and the same text (`matchAt`).  `Rule: x` and
`Assumes: y` differ in their first unit, so no entry of one kind equals a
candidate of the other.  The harness writes, for each candidate, 1 in `r1` when
it is unquoted in the shorter text (it is in the result) and 1 in `r2` when it
is unquoted in the longer one. -/

/-- The unit `u[i]`, or a line feed at `i = len`. -/
def unitAt : Proc where
  params := ["i", "len"]
  locals := []
  body := IF (V "i" <? V "len") (RETURN (A "u" (V "i"))) (RETURN 10)

/-- Whether the entry of the line that ends at `e` is candidate `c`: 1 or 0. -/
def matchAt : Proc where
  params := ["c", "e"]
  locals := ["kind", "len", "x", "y", "o", "p", "eq", "k", "a", "b"]
  body :=
    "kind" ::= 0 ;;
    WHEN (V "c" ==? 0) ("kind" ::= 1) ;;
    "len" ::= A "cl" (V "c") ;;
    "x" ::= A "qk" (V "e") ;;
    "y" ::= A "ql" (V "e") ;;
    "o" ::= A "qo" (V "e") ;;
    "p" ::= A "co" (V "c") ;;
    "eq" ::= 0 ;;
    WHEN ((V "x" ==? V "kind") &&? (V "y" ==? V "len"))
      ("eq" ::= 1 ;; "k" ::= 0 ;;
        WHILE ((V "k" <? V "len") &&? (V "eq" ==? 1))
          ("a" ::= A "qp" (V "o" + V "k") ;; "b" ::= A "cp" (V "p" + V "k") ;;
            WHEN (V "a" !=? V "b") ("eq" ::= 0) ;;
            "k" ::= V "k" + 1)) ;;
    RETURN (V "eq")

/-- Whether some line of `u[0..len)` quotes candidate `c`: 1 or 0. -/
def isQuoted : Proc where
  params := ["c", "len"]
  locals := ["f", "i", "ch", "m"]
  body :=
    "f" ::= 0 ;; "i" ::= 0 ;;
    WHILE (V "i" <=? V "len")
      ("ch" ::= CALL "unitAt" [V "i", V "len"] ;;
        WHEN (V "ch" ==? 10)
          ("m" ::= CALL "matchAt" [V "c", V "i"] ;;
            WHEN (V "m" ==? 1) ("f" ::= 1)) ;;
        "i" ::= V "i" + 1) ;;
    RETURN (V "f")

/-- Both calls, candidate by candidate: `r1` for `u[0..n)`, `r2` for `u[0..nu)`. -/
def both : Proc where
  params := []
  locals := ["c", "q1", "q2"]
  body :=
    "c" ::= 0 ;;
    WHILE (V "c" <? G "nc")
      ("q1" ::= CALL "isQuoted" [V "c", G "n"] ;;
        "q2" ::= CALL "isQuoted" [V "c", G "nu"] ;;
        A "r1" (V "c") ::= 1 - V "q1" ;;
        A "r2" (V "c") ::= 1 - V "q2" ;;
        "c" ::= V "c" + 1)

def main : Proc where
  params := []
  locals := []
  body := CALL "both" []

def prog : Program where
  ints := ["n", "nu", "nc", "QP", "CP"]
  arrays := [("u", G "nu"), ("qk", G "nu" + 1), ("qo", G "nu" + 1), ("ql", G "nu" + 1),
    ("qp", G "QP"), ("co", G "nc"), ("cl", G "nc"), ("cp", G "CP"), ("r1", G "nc"),
    ("r2", G "nc")]
  procs := [("main", main), ("both", both), ("isQuoted", isQuoted), ("matchAt", matchAt),
    ("unitAt", unitAt)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Adding lines to a text never adds an unquoted rule line".
`Assumes: the added lines follow a line break`: `u[n] = 10`, with `n < nu`.
`Assumes: the text, the rule text and the Assumes lines are any strings`: any
units in `u`, in `cp` and in each line's entry.
`Assumes: String.prototype.normalize follows Unicode NFC, which leaves a carriage
return ending a line in place`: used by the ledger (the shorter text's last line).

`pre`: the sizes are at least 0, there is at least the `Rule:` candidate, the
line feed is at `u[n]`, and every entry and candidate text lies in its pool.
`post`: every candidate that is unquoted in the longer text is unquoted in the
shorter one. -/

def spec : Spec where
  pre := fun σ =>
    0 ≤ σ.gv "n" ∧ σ.gv "n" < σ.gv "nu" ∧ 1 ≤ σ.gv "nc" ∧ 0 ≤ σ.gv "QP" ∧ 0 ≤ σ.gv "CP" ∧
      (σ.arr "u")[(σ.gv "n").toNat]?.getD 0 = 10 ∧
      (∀ e, e ≤ (σ.gv "nu").toNat →
        0 ≤ (σ.arr "qo")[e]?.getD 0 ∧ 0 ≤ (σ.arr "ql")[e]?.getD 0 ∧
          (σ.arr "qo")[e]?.getD 0 + (σ.arr "ql")[e]?.getD 0 ≤ σ.gv "QP") ∧
      (∀ c, c < (σ.gv "nc").toNat →
        0 ≤ (σ.arr "co")[c]?.getD 0 ∧ 0 ≤ (σ.arr "cl")[c]?.getD 0 ∧
          (σ.arr "co")[c]?.getD 0 + (σ.arr "cl")[c]?.getD 0 ≤ σ.gv "CP")
  post := fun σ e =>
    ∀ c, c < (σ.gv "nc").toNat →
      (e.state.arr "r2")[c]?.getD 0 = 1 → (e.state.arr "r1")[c]?.getD 0 = 1

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def ints (s : String) : List Int := (s.splitOn " ").filterMap String.toInt?

/-- Offsets, lengths and the pool of a list of strings. -/
def pool (xs : List (List Int)) : List Int × List Int × List Int :=
  xs.foldl (fun (acc : List Int × List Int × List Int) x =>
    (acc.1 ++ [(acc.2.2.length : Int)], acc.2.1 ++ [(x.length : Int)], acc.2.2 ++ x)) ([], [], [])

def rulePrefix : List Int := [82, 117, 108, 101, 58, 32]
def assumesPrefix : List Int := [65, 115, 115, 117, 109, 101, 115, 58, 32]

/-- The candidates flagged 1 in `r`, as strings: `units` of each, `;` between them. -/
def flagged (cands : List (List Int)) (r : List Int) : String :=
  ";".intercalate <| (List.range cands.length).filterMap fun (c : Nat) =>
    if (r[c]?.getD 0 : Int) = 1 then
      some (",".intercalate (((if c = 0 then rulePrefix else assumesPrefix) ++
        (cands[c]?.getD [])).map toString))
    else none

def runCase (key : String) (n : Int) (us : List Int) (cands : List (List Int)) (kinds : List Int)
    (rests : List (List Int)) : String :=
  let q := pool rests
  let c := pool cands
  let gvals : List (GVar × Int) := [("n", n), ("nu", us.length), ("nc", cands.length),
    ("QP", q.2.2.length), ("CP", c.2.2.length)]
  let contents : List (GAVar × Array Int) := [("u", us.toArray), ("qk", kinds.toArray),
    ("qo", q.1.toArray), ("ql", q.2.1.toArray), ("qp", q.2.2.toArray), ("co", c.1.toArray),
    ("cl", c.2.1.toArray), ("cp", c.2.2.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 10000000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      s!"[{key}] => r1={flagged cands (e.state.arr "r1")} r2={flagged cands (e.state.arr "r2")} | spec: {sp}"
  | .done (.error _, _) => s!"[{key}] => FAULT | spec: no final state"
  | _ => s!"[{key}] => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "lean-cases.txt")
  for l in (s.splitOn "\n").dropLast do
    match l.splitOn "|" with
    | [key, n, us, cs, ks, rs] =>
        IO.println (runCase key ((String.toInt? n).getD 0) (ints us) ((cs.splitOn ";").map ints)
          (ints ks) ((rs.splitOn ";").map ints))
    | _ => IO.println s!"[{l}] => BADCASE | spec: no final state"

#eval runAll

end Leadline.UnquotedRuleLines
