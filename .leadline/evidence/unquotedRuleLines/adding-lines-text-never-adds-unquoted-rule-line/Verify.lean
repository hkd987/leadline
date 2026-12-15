/-
Leadline dogfood run: `unquotedRuleLines` in `packages/core/src/text.ts` (copied
unchanged as `text.ts`), against the rule "Adding lines to a text never adds an
unquoted rule line" (pattern: monotonic).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.UnquotedRuleLines

open LHL LHL.WP LHL.Interp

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

/-! ## Checks against the tests

The rule's scenario: the rule `The fee is never negative`, which assumes `the
cap is set`; the text quotes only `Rule: The fee is never negative`, so the
`Assumes:` line is unquoted; with `Assumes: the cap is set` added on a new line,
no line is unquoted.  The entries are what `QUOTED_LINE` gives for each line.
Also: an entry of the wrong kind, an entry whose text differs, a line with no
entry, and the empty text.  `post` accepts the scenario's flags and rejects a
candidate that only the longer text leaves unquoted. -/

def codes (s : String) : List Int := s.toList.map (fun c => (c.toNat : Int))

/-- Offsets, lengths and the pool of a list of strings. -/
def pool (xs : List (List Int)) : List Int × List Int × List Int :=
  xs.foldl (fun (acc : List Int × List Int × List Int) x =>
    (acc.1 ++ [(acc.2.2.length : Int)], acc.2.1 ++ [(x.length : Int)], acc.2.2 ++ x)) ([], [], [])

/-- The longer text `us`, the shorter one's length `n`, the candidates' texts, and the entry
of the line that ends at each place (`-1` for none). -/
def input (us : List Int) (n : Nat) (cands : List (List Int)) (ents : List (Nat × Int × List Int)) :
    State :=
  let es := (List.range (us.length + 1)).map fun e =>
    ((ents.find? (·.1 == e)).map (·.2)).getD (-1, [])
  let q := pool (es.map (·.2))
  let c := pool cands
  mkEntry prog
    (vals [("n", n), ("nu", us.length), ("nc", cands.length), ("QP", q.2.2.length),
      ("CP", c.2.2.length)])
    (arrs [("u", us), ("qk", es.map (·.1)), ("qo", q.1), ("ql", q.2.1), ("qp", q.2.2),
      ("co", c.1), ("cl", c.2.1), ("cp", c.2.2)])

def result (us : List Int) (n : Nat) (cands : List (List Int)) (ents : List (Nat × Int × List Int)) :
    Option (List Int × List Int) :=
  match runMain prog 100000 (input us n cands ents) [] with
  | .done (.ok e, _) => some (e.state.arr "r1", e.state.arr "r2")
  | _ => none

def rule1 : List Int := codes "Rule: The fee is never negative"

set_option maxRecDepth 100000 in
example : result (rule1 ++ [10] ++ codes "Assumes: the cap is set") rule1.length
      [codes "The fee is never negative", codes "the cap is set"]
      [(rule1.length, 1, codes "The fee is never negative"),
        (rule1.length + 24, 0, codes "the cap is set")] =
    some ([0, 1], [0, 0]) := by decide
set_option maxRecDepth 100000 in
example : result (codes "ab" ++ [10] ++ codes "cd") 2 [codes "x", codes "y"]
      [(2, 0, codes "x"), (5, 1, codes "y")] =
    some ([1, 1], [1, 1]) := by decide
set_option maxRecDepth 100000 in
example : result (codes "ab" ++ [10] ++ codes "cd") 2 [codes "x", codes "y"]
      [(2, 1, codes "x"), (5, 0, codes "yy")] =
    some ([0, 1], [0, 1]) := by decide
example : result [10] 0 [[]] [(0, 1, []), (1, 1, [])] = some ([0], [0]) := by decide
example : result [10, 97] 0 [codes "a"] [(2, 1, codes "a")] = some ([1], [0]) := by decide

def final (r1 r2 : List Int) : State :=
  (((input [10] 0 (r1.map fun _ => []) []).updArr "r1" r1).updArr "r2" r2)

example : spec.post (input [10] 0 [[], []] []) (.ok (final [0, 1] [0, 0])) := by
  simp only [spec]; decide
example : ¬ spec.post (input [10] 0 [[], []] []) (.ok (final [0, 0] [0, 1])) := by
  simp only [spec]; decide

/-! ## Proof -/

theorem iff_t {a b : Prop} (ha : a) (hb : b) : a ↔ b := ⟨fun _ => hb, fun _ => ha⟩
theorem iff_f {a b : Prop} (ha : ¬ a) (hb : ¬ b) : a ↔ b :=
  ⟨fun h => absurd h ha, fun h => absurd h hb⟩

/-- Candidate `c`'s kind: 1 (`Rule`) for the first, 0 (`Assumes`) for the others. -/
def kindOf (c : Int) : Int := if c = 0 then 1 else 0

/-- The first `k` units of the entry text of the line ending at `e` and of candidate `c`'s
text are the same. -/
def AllEq (γ : GlobalState) (c e : Int) (k : Nat) : Prop :=
  ∀ q, q < k → (γ.arrs "qp")[((γ.arrs "qo")[e.toNat]?.getD 0).toNat + q]?.getD 0 =
    (γ.arrs "cp")[((γ.arrs "co")[c.toNat]?.getD 0).toNat + q]?.getD 0

/-- The entry of the line that ends at `e` is candidate `c`: the same kind and the same text. -/
def M (γ : GlobalState) (c e : Int) : Prop :=
  (γ.arrs "qk")[e.toNat]?.getD 0 = kindOf c ∧
    (γ.arrs "ql")[e.toNat]?.getD 0 = (γ.arrs "cl")[c.toNat]?.getD 0 ∧
    AllEq γ c e ((γ.arrs "cl")[c.toNat]?.getD 0).toNat

/-- A line of `u[0..len)` ends at `e`. -/
def LineEnd (γ : GlobalState) (len e : Int) : Prop :=
  0 ≤ e ∧ e ≤ len ∧ (e = len ∨ (γ.arrs "u")[e.toNat]?.getD 0 = 10)

theorem allEq_zero (γ : GlobalState) (c e : Int) (k : Nat) (hk : k = 0) : AllEq γ c e k := by
  subst hk; intro q hq; exact absurd hq (by omega)

theorem allEq_succ (γ : GlobalState) (c e : Int) (k k' i j : Nat) (h : AllEq γ c e k)
    (hi : i = ((γ.arrs "qo")[e.toNat]?.getD 0).toNat + k)
    (hj : j = ((γ.arrs "co")[c.toNat]?.getD 0).toNat + k)
    (hq : (γ.arrs "qp")[i]?.getD 0 = (γ.arrs "cp")[j]?.getD 0) (hk : k' = k + 1) :
    AllEq γ c e k' := by
  subst hi hj hk
  intro q hq'
  by_cases e' : q = k
  · subst e'; exact hq
  · exact h q (by omega)

theorem allEq_stop (γ : GlobalState) (c e : Int) (k k' i j : Nat)
    (hi : i = ((γ.arrs "qo")[e.toNat]?.getD 0).toNat + k)
    (hj : j = ((γ.arrs "co")[c.toNat]?.getD 0).toNat + k)
    (hq : ¬ (γ.arrs "qp")[i]?.getD 0 = (γ.arrs "cp")[j]?.getD 0) (hk : k' = k + 1) :
    ¬ AllEq γ c e k' := by
  subst hi hj hk
  intro h; exact hq (h k (by omega))

theorem allEq_mono (γ : GlobalState) (c e : Int) (k k' : Nat) (h : AllEq γ c e k') (hk : k ≤ k') :
    AllEq γ c e k := fun q hq => h q (by omega)

theorem ex_succ_yes {P : Int → Prop} {i : Int} (hP : P i) : ∃ e, e < i + 1 ∧ P e :=
  ⟨i, by omega, hP⟩

theorem ex_succ_no {P : Int → Prop} {i : Int} (hP : ¬ P i) :
    (∃ e, e < i + 1 ∧ P e) ↔ (∃ e, e < i ∧ P e) := by
  constructor
  · rintro ⟨e, he, hp⟩
    by_cases h : e = i
    · subst h; exact absurd hp hP
    · exact ⟨e, by omega, hp⟩
  · rintro ⟨e, he, hp⟩; exact ⟨e, by omega, hp⟩

theorem ex_drop {P : Int → Prop} {i : Int} (h : ∀ e, P e → e < i) :
    (∃ e, e < i ∧ P e) ↔ (∃ e, P e) :=
  ⟨fun ⟨e, _, hp⟩ => ⟨e, hp⟩, fun ⟨e, hp⟩ => ⟨e, h e hp, hp⟩⟩

theorem lineEnd_mono (γ : GlobalState) (n nu e : Int) (h : LineEnd γ n e) (hn : n < nu)
    (h10 : (γ.arrs "u")[n.toNat]?.getD 0 = 10) : LineEnd γ nu e := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, by omega, Or.inr ?_⟩
  rcases h2 with h2 | h2
  · subst h2; exact h10
  · exact h2

/-- The sizes, and every entry and candidate text inside its pool. -/
@[irreducible] def WF (γ : GlobalState) : Prop :=
  0 ≤ γ.vars "n" ∧ γ.vars "n" < γ.vars "nu" ∧ 1 ≤ γ.vars "nc" ∧ 0 ≤ γ.vars "QP" ∧
    0 ≤ γ.vars "CP" ∧ (γ.arrs "u").length = (γ.vars "nu").toNat ∧
    (γ.arrs "qk").length = (γ.vars "nu").toNat + 1 ∧
    (γ.arrs "qo").length = (γ.vars "nu").toNat + 1 ∧
    (γ.arrs "ql").length = (γ.vars "nu").toNat + 1 ∧
    (γ.arrs "qp").length = (γ.vars "QP").toNat ∧ (γ.arrs "co").length = (γ.vars "nc").toNat ∧
    (γ.arrs "cl").length = (γ.vars "nc").toNat ∧ (γ.arrs "cp").length = (γ.vars "CP").toNat ∧
    (∀ e, e ≤ (γ.vars "nu").toNat →
      0 ≤ (γ.arrs "qo")[e]?.getD 0 ∧ 0 ≤ (γ.arrs "ql")[e]?.getD 0 ∧
        (γ.arrs "qo")[e]?.getD 0 + (γ.arrs "ql")[e]?.getD 0 ≤ γ.vars "QP") ∧
    (∀ c, c < (γ.vars "nc").toNat →
      0 ≤ (γ.arrs "co")[c]?.getD 0 ∧ 0 ≤ (γ.arrs "cl")[c]?.getD 0 ∧
        (γ.arrs "co")[c]?.getD 0 + (γ.arrs "cl")[c]?.getD 0 ≤ γ.vars "CP")

theorem wf_parts (γ : GlobalState) (h : WF γ) :
    0 ≤ γ.vars "n" ∧ γ.vars "n" < γ.vars "nu" ∧ 1 ≤ γ.vars "nc" ∧ 0 ≤ γ.vars "QP" ∧
    0 ≤ γ.vars "CP" ∧ (γ.arrs "u").length = (γ.vars "nu").toNat ∧
    (γ.arrs "qk").length = (γ.vars "nu").toNat + 1 ∧
    (γ.arrs "qo").length = (γ.vars "nu").toNat + 1 ∧
    (γ.arrs "ql").length = (γ.vars "nu").toNat + 1 ∧
    (γ.arrs "qp").length = (γ.vars "QP").toNat ∧ (γ.arrs "co").length = (γ.vars "nc").toNat ∧
    (γ.arrs "cl").length = (γ.vars "nc").toNat ∧ (γ.arrs "cp").length = (γ.vars "CP").toNat ∧
    (∀ e, e ≤ (γ.vars "nu").toNat →
      0 ≤ (γ.arrs "qo")[e]?.getD 0 ∧ 0 ≤ (γ.arrs "ql")[e]?.getD 0 ∧
        (γ.arrs "qo")[e]?.getD 0 + (γ.arrs "ql")[e]?.getD 0 ≤ γ.vars "QP") ∧
    (∀ c, c < (γ.vars "nc").toNat →
      0 ≤ (γ.arrs "co")[c]?.getD 0 ∧ 0 ≤ (γ.arrs "cl")[c]?.getD 0 ∧
        (γ.arrs "co")[c]?.getD 0 + (γ.arrs "cl")[c]?.getD 0 ≤ γ.vars "CP") := by
  unfold WF at h; exact h

theorem wf_mk (γ : GlobalState) (h1 : 0 ≤ γ.vars "n") (h2 : γ.vars "n" < γ.vars "nu")
    (h3 : 1 ≤ γ.vars "nc") (h4 : 0 ≤ γ.vars "QP") (h5 : 0 ≤ γ.vars "CP")
    (h6 : (γ.arrs "u").length = (γ.vars "nu").toNat)
    (h7 : (γ.arrs "qk").length = (γ.vars "nu").toNat + 1)
    (h8 : (γ.arrs "qo").length = (γ.vars "nu").toNat + 1)
    (h9 : (γ.arrs "ql").length = (γ.vars "nu").toNat + 1)
    (h10 : (γ.arrs "qp").length = (γ.vars "QP").toNat)
    (h11 : (γ.arrs "co").length = (γ.vars "nc").toNat)
    (h12 : (γ.arrs "cl").length = (γ.vars "nc").toNat)
    (h13 : (γ.arrs "cp").length = (γ.vars "CP").toNat)
    (h14 : ∀ e, e ≤ (γ.vars "nu").toNat →
      0 ≤ (γ.arrs "qo")[e]?.getD 0 ∧ 0 ≤ (γ.arrs "ql")[e]?.getD 0 ∧
        (γ.arrs "qo")[e]?.getD 0 + (γ.arrs "ql")[e]?.getD 0 ≤ γ.vars "QP")
    (h15 : ∀ c, c < (γ.vars "nc").toNat →
      0 ≤ (γ.arrs "co")[c]?.getD 0 ∧ 0 ≤ (γ.arrs "cl")[c]?.getD 0 ∧
        (γ.arrs "co")[c]?.getD 0 + (γ.arrs "cl")[c]?.getD 0 ≤ γ.vars "CP") : WF γ := by
  unfold WF; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem wf_congr (γ g : GlobalState) (h : WF γ) (hv : g.vars = γ.vars)
    (hu : g.arrs "u" = γ.arrs "u") (hqk : g.arrs "qk" = γ.arrs "qk")
    (hqo : g.arrs "qo" = γ.arrs "qo") (hql : g.arrs "ql" = γ.arrs "ql")
    (hqp : g.arrs "qp" = γ.arrs "qp") (hco : g.arrs "co" = γ.arrs "co")
    (hcl : g.arrs "cl" = γ.arrs "cl") (hcp : g.arrs "cp" = γ.arrs "cp") : WF g := by
  unfold WF at h ⊢
  rw [hv, hu, hqk, hqo, hql, hqp, hco, hcl, hcp]; exact h

def unitAtSpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ i.2.tail.headD 0 ∧
      i.2.tail.headD 0 ≤ (i.1.arrs "u").length)
    fun i v γ' => γ' = i.1 ∧
      (v = 10 ↔ (i.2.headD 0 = i.2.tail.headD 0 ∨
        (i.1.arrs "u")[(i.2.headD 0).toNat]?.getD 0 = 10))

def matchAtSpec : Contract :=
  .returning
    (fun i => WF i.1 ∧ 0 ≤ i.2.headD 0 ∧ i.2.headD 0 < i.1.vars "nc" ∧
      0 ≤ i.2.tail.headD 0 ∧ i.2.tail.headD 0 ≤ i.1.vars "nu")
    fun i v γ' => γ' = i.1 ∧ (v = 1 ↔ M i.1 (i.2.headD 0) (i.2.tail.headD 0))

def isQuotedSpec : Contract :=
  .returning
    (fun i => WF i.1 ∧ 0 ≤ i.2.headD 0 ∧ i.2.headD 0 < i.1.vars "nc" ∧
      0 ≤ i.2.tail.headD 0 ∧ i.2.tail.headD 0 ≤ i.1.vars "nu")
    fun i v γ' => γ' = i.1 ∧ (v = 0 ∨ v = 1) ∧
      (v = 1 ↔ ∃ e, LineEnd i.1 (i.2.tail.headD 0) e ∧ M i.1 (i.2.headD 0) e)

def bothSpec : Contract :=
  .void
    (fun i => WF i.1 ∧ (i.1.arrs "u")[(i.1.vars "n").toNat]?.getD 0 = 10 ∧
      (i.1.arrs "r1").length = (i.1.vars "nc").toNat ∧
      (i.1.arrs "r2").length = (i.1.vars "nc").toNat)
    fun i γ' => ∀ c, c < (i.1.vars "nc").toNat →
      (γ'.arrs "r2")[c]?.getD 0 = 1 → (γ'.arrs "r1")[c]?.getD 0 = 1

def specs : List (PName × Contract) :=
  [("both", bothSpec), ("isQuoted", isQuotedSpec), ("matchAt", matchAtSpec),
    ("unitAt", unitAtSpec)]

/-! ### `unitAt` -/

theorem body_unitAt :
    ProcWp (specContracts prog.table specs) unitAtSpec prog.table "unitAt" := by
  refine ⟨unitAt, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [i, len], _ =>
    obtain ⟨hi, hil, hl⟩ := hpre
    simp only [List.headD_cons, List.tail_cons] at hi hil hl
    simp only [unitAt, unitAtSpec]
    wp_if h
    · have hb : i.toNat < (γ.arrs "u").length := by omega
      wp_steps [hi, hb]
      wp_eval
      omega
    · wp_steps
      wp_eval
      simp only [true_iff]
      left
      omega

/-! ### `matchAt`: 1 exactly when the entry is the candidate -/

def MI (γ : GlobalState) (c e : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "len" = (γ.arrs "cl")[c.toNat]?.getD 0 ∧
    τ.lv "o" = (γ.arrs "qo")[e.toNat]?.getD 0 ∧ τ.lv "p" = (γ.arrs "co")[c.toNat]?.getD 0 ∧
    0 ≤ τ.lv "k" ∧ τ.lv "k" ≤ τ.lv "len" ∧ (τ.lv "eq" = 0 ∨ τ.lv "eq" = 1) ∧
    (τ.lv "eq" = 1 ↔ AllEq γ c e (τ.lv "k").toNat)

set_option maxHeartbeats 8000000 in
theorem body_matchAt :
    ProcWp (specContracts prog.table specs) matchAtSpec prog.table "matchAt" := by
  refine ⟨matchAt, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [c, e], _ =>
    obtain ⟨hwf, hc0, hcn, he0, hen⟩ := hpre
    simp only [List.headD_cons, List.tail_cons] at hwf hc0 hcn he0 hen
    obtain ⟨-, -, -, -, -, -, hqkl, hqol, hqll, hqpl, hcol, hcll, hcpl, hq, hcp⟩ :=
      wf_parts _ hwf
    obtain ⟨hqo0, hql0, hqb⟩ := hq e.toNat (by omega)
    obtain ⟨hco0, hcl0, hcb⟩ := hcp c.toNat (by omega)
    have bc : c.toNat < (γ.arrs "cl").length := by omega
    have bco : c.toNat < (γ.arrs "co").length := by omega
    have bk : e.toNat < (γ.arrs "qk").length := by omega
    have bl : e.toNat < (γ.arrs "ql").length := by omega
    have bo : e.toNat < (γ.arrs "qo").length := by omega
    simp only [matchAt, matchAtSpec]
    wp_step
    wp_if hc
    all_goals wp_step
    all_goals
      have hk : kindOf c = (if c = 0 then 1 else 0) := rfl
      wp_step [hc0, bc]
      wp_step [he0, bk]
      wp_step [he0, bl]
      wp_step [he0, bo]
      wp_step [hc0, bco]
      wp_step
      wp_if hm
      · wp_steps
        wp_while MI γ c e
        case init =>
          wp_eval [MI]
          and_intros
          all_goals first | rfl | omega | skip
          all_goals
            simp only [true_iff]
            exact allEq_zero _ _ _ _ (by omega)
        case guard => intro τ _; wp_eval
        case body =>
          rintro ⟨g, l⟩ ⟨hg, hlv, hov, hpv, hk0, hkl, heq, hiff⟩ hgd
          wp_eval at hg hlv hov hpv hk0 hkl heq hiff hgd
          subst g
          have ha0 : 0 ≤ l "o" + l "k" := by omega
          have hab : (l "o" + l "k").toNat < (γ.arrs "qp").length := by omega
          have hb0 : 0 ≤ l "p" + l "k" := by omega
          have hbb : (l "p" + l "k").toNat < (γ.arrs "cp").length := by omega
          have hall : AllEq γ c e (l "k").toNat := hiff.1 (by omega)
          wp_step [ha0, hab]
          wp_step [hb0, hbb]
          wp_if hne
          · wp_steps
            wp_eval [MI]
            and_intros
            all_goals first | rfl | omega | skip
            all_goals
              simp only [false_iff]
              refine allEq_stop γ c e (l "k").toNat _ (l "o" + l "k").toNat
                (l "p" + l "k").toNat (by omega) (by omega) ?_ (by omega)
              first | exact hne | omega
          · wp_steps
            wp_eval [MI]
            and_intros
            all_goals first | rfl | omega | skip
            all_goals
              refine iff_t (by omega) (allEq_succ γ c e (l "k").toNat _ (l "o" + l "k").toNat
                (l "p" + l "k").toNat hall (by omega) (by omega) ?_ (by omega))
              first | exact hne | omega
        case exit =>
          rintro ⟨g, l⟩ ⟨hg, hlv, hov, hpv, hk0, hkl, heq, hiff⟩ hgd
          wp_eval at hg hlv hov hpv hk0 hkl heq hiff hgd
          subst g
          wp_steps
          wp_eval
          rcases heq with h0 | h1
          · refine iff_f (by omega) ?_
            rintro ⟨-, -, hM⟩
            exact (by omega : ¬ l "eq" = 1) (hiff.2 (allEq_mono _ _ _ _ _ hM (by omega)))
          · refine iff_t (by omega) ⟨by simp only [kindOf]; split <;> omega, by omega, ?_⟩
            have := hiff.1 h1
            rwa [show (l "k").toNat = ((γ.arrs "cl")[c.toNat]?.getD 0).toNat by omega] at this
      · wp_steps
        wp_eval
        simp only [false_iff]
        rintro ⟨h1, h2, -⟩
        simp only [kindOf] at h1
        split at h1 <;> omega

/-! ### `isQuoted`: 1 exactly when some line's entry is the candidate -/

def QI (γ : GlobalState) (c len : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "c" = c ∧ τ.lv "len" = len ∧ 0 ≤ τ.lv "i" ∧ τ.lv "i" ≤ len + 1 ∧
    (τ.lv "f" = 0 ∨ τ.lv "f" = 1) ∧
    (τ.lv "f" = 1 ↔ ∃ e, e < τ.lv "i" ∧ LineEnd γ len e ∧ M γ c e)

set_option maxHeartbeats 8000000 in
theorem body_isQuoted :
    ProcWp (specContracts prog.table specs) isQuotedSpec prog.table "isQuoted" := by
  refine ⟨isQuoted, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [c, len], _ =>
    obtain ⟨hwf, hc0, hcn, hl0, hln⟩ := hpre
    simp only [List.headD_cons, List.tail_cons] at hwf hc0 hcn hl0 hln
    obtain ⟨-, -, -, -, -, hul, -⟩ := wf_parts _ hwf
    simp only [isQuoted, isQuotedSpec]
    wp_steps
    wp_while QI γ c len
    case init =>
      wp_eval [QI]
      and_intros
      all_goals first | rfl | omega | skip
      all_goals
        simp only [false_iff]
        rintro ⟨e, he, ⟨h0, -⟩, -⟩
        omega
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hg, hcv, hlv, hi0, hil, hf, hiff⟩ hgd
      wp_eval at hg hcv hlv hi0 hil hf hiff hgd
      subst g
      wp_call
      case pre => wp_eval; omega
      case post =>
        intro ch γ₁ ⟨hγ₁, hch⟩
        try wp_eval at hγ₁
        try wp_eval at hch
        subst γ₁
        wp_if h10
        · have hLE : LineEnd γ len (l "i") := by
            refine ⟨hi0, by omega, ?_⟩
            rcases hch.1 h10 with h | h
            · left; omega
            · right; exact h
          wp_call
          case pre => wp_eval; exact ⟨hwf, by omega, by omega, by omega, by omega⟩
          case post =>
            intro m γ₂ ⟨hγ₂, hm⟩
            try wp_eval at hγ₂
            try wp_eval at hm
            subst γ₂
            wp_if hm1
            · have hM : M γ c (l "i") := by rw [← hcv]; exact hm.1 hm1
              wp_steps
              wp_eval [QI]
              and_intros
              all_goals first | rfl | omega | skip
              all_goals
                simp only [true_iff]
                exact ex_succ_yes ⟨hLE, hM⟩
            · have hM : ¬ M γ c (l "i") := fun h => hm1 (hm.2 (by rw [hcv]; exact h))
              wp_steps
              wp_eval [QI]
              and_intros
              all_goals first | rfl | omega | skip
              all_goals
                rw [ex_succ_no (fun h => hM h.2)]
                exact hiff
        · have hLE : ¬ LineEnd γ len (l "i") := by
            rintro ⟨_, _, h | h⟩
            · exact h10 (hch.2 (Or.inl (by omega)))
            · exact h10 (hch.2 (Or.inr h))
          wp_steps
          wp_eval [QI]
          and_intros
          all_goals first | rfl | omega | skip
          all_goals
            rw [ex_succ_no (fun h => hLE h.1)]
            exact hiff
    case exit =>
      rintro ⟨g, l⟩ ⟨hg, hcv, hlv, hi0, hil, hf, hiff⟩ hgd
      wp_eval at hg hcv hlv hi0 hil hf hiff hgd
      subst g
      wp_steps
      wp_eval
      refine ⟨hf, hiff.trans (ex_drop fun e ⟨⟨_, h1, _⟩, _⟩ => by omega)⟩

/-! ### `both`: a candidate unquoted in the longer text is unquoted in the shorter -/

def BI (γ : GlobalState) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "u" = γ.arrs "u" ∧ τ.arr "qk" = γ.arrs "qk" ∧
    τ.arr "qo" = γ.arrs "qo" ∧ τ.arr "ql" = γ.arrs "ql" ∧ τ.arr "qp" = γ.arrs "qp" ∧
    τ.arr "co" = γ.arrs "co" ∧ τ.arr "cl" = γ.arrs "cl" ∧ τ.arr "cp" = γ.arrs "cp" ∧
    (τ.arr "r1").length = (γ.vars "nc").toNat ∧ (τ.arr "r2").length = (γ.vars "nc").toNat ∧
    0 ≤ τ.lv "c" ∧ τ.lv "c" ≤ γ.vars "nc" ∧
    ∀ c, c < (τ.lv "c").toNat → (τ.arr "r2")[c]?.getD 0 = 1 → (τ.arr "r1")[c]?.getD 0 = 1

set_option maxHeartbeats 8000000 in
theorem body_both : ProcWp (specContracts prog.table specs) bothSpec prog.table "both" := by
  refine ⟨both, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [], _ =>
    obtain ⟨hwf, hu10, hr1l, hr2l⟩ := hpre
    simp only at hwf hu10 hr1l hr2l
    obtain ⟨hn0, hnnu, hnc, -⟩ := wf_parts _ hwf
    simp only [both, bothSpec]
    wp_steps
    wp_while BI γ
    case init =>
      wp_eval [BI]
      and_intros
      all_goals first | rfl | omega | assumption | skip
      all_goals (intro q hq; omega)
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨⟨gv, ga⟩, l⟩ ⟨hv, hu, hqk, hqo, hql, hqp, hco, hcl, hcp, hr1, hr2, hc0, hcn, hall⟩ hgd
      wp_eval at hv hu hqk hqo hql hqp hco hcl hcp hr1 hr2 hc0 hcn hall hgd
      subst hv
      have hwf' : WF ⟨γ.vars, ga⟩ := wf_congr γ _ hwf rfl hu hqk hqo hql hqp hco hcl hcp
      have hu10' : (ga "u")[(γ.vars "n").toNat]?.getD 0 = 10 := by rw [hu]; exact hu10
      wp_call
      case pre =>
        try wp_eval
        and_intros
        all_goals first | exact hwf' | omega
      case post =>
        intro q1 γ₁ ⟨hγ₁, hq1, hq1i⟩
        try wp_eval at hγ₁
        try wp_eval at hq1
        try wp_eval at hq1i
        subst γ₁
        wp_call
        case pre =>
          try wp_eval
          and_intros
          all_goals first | exact hwf' | omega
        case post =>
          intro q2 γ₂ ⟨hγ₂, hq2, hq2i⟩
          try wp_eval at hγ₂
          try wp_eval at hq2
          try wp_eval at hq2i
          subst γ₂
          have himp : q1 = 1 → q2 = 1 := fun h => by
            obtain ⟨e, hle, hm⟩ := hq1i.1 h
            exact hq2i.2 ⟨e, lineEnd_mono _ _ _ _ hle hnnu hu10', hm⟩
          have hb1 : (l "c").toNat < (ga "r1").length := by omega
          have hb2 : (l "c").toNat < (ga "r2").length := by omega
          wp_steps [hc0, hb1, hb2]
          wp_eval [BI]
          and_intros
          all_goals first | rfl | omega | assumption | (simp [hr1]; done) | (simp [hr2]; done) | skip
          all_goals
            intro c' hc' h
            by_cases e : (l "c").toNat = c'
            · rw [if_pos ⟨e, hb2⟩] at h
              rw [if_pos ⟨e, hb1⟩]
              rcases hq1 with h0 | h1
              · omega
              · have := himp h1; omega
            · rw [if_neg (fun h' => e h'.1)] at h
              rw [if_neg (fun h' => e h'.1)]
              exact hall c' (by omega) h
    case exit =>
      rintro ⟨⟨gv, ga⟩, l⟩ ⟨hv, hu, hqk, hqo, hql, hqp, hco, hcl, hcp, hr1, hr2, hc0, hcn, hall⟩ hgd
      wp_eval at hv hu hqk hqo hql hqp hco hcl hcp hr1 hr2 hc0 hcn hall hgd
      subst hv
      wp_steps
      try wp_eval
      intro c' hc' h
      exact hall c' (by omega) h

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_both
  · split at hs
    · cases hs; subst_vars; exact body_isQuoted
    · split at hs
      · cases hs; subst_vars; exact body_matchAt
      · split at hs
        · cases hs; subst_vars; exact body_unitAt
        · cases hs

/-! ## The theorem -/

theorem unquotedRuleLines_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hu := hlen "u"
  have hqk := hlen "qk"
  have hqo := hlen "qo"
  have hql := hlen "ql"
  have hqp := hlen "qp"
  have hco := hlen "co"
  have hcl := hlen "cl"
  have hcp := hlen "cp"
  have hr1 := hlen "r1"
  have hr2 := hlen "r2"
  simp [prog, findSize, evalExpr, IntBinOp.apply] at hu hqk hqo hql hqp hco hcl hcp hr1 hr2
  simp only [spec] at hpre
  wp_eval at hpre
  obtain ⟨hn, hnnu, hnc, hQP, hCP, hu10, hq, hc⟩ := hpre
  have e1 : (gv "nu" + 1).toNat = (gv "nu").toNat + 1 := by omega
  simp only [main]
  wp_call
  case pre =>
    try wp_eval
    exact ⟨wf_mk _ hn hnnu hnc hQP hCP hu (hqk.trans e1) (hqo.trans e1) (hql.trans e1) hqp hco
      hcl hcp hq hc, hu10, hr1, hr2⟩
  case post =>
    intro γ₁ hpost
    wp_steps
    try simp only [spec]
    try wp_eval
    exact hpost

end Leadline.UnquotedRuleLines
