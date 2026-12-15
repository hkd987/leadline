/-
Leadline dogfood run: `slugify` and `isRuleId` in `packages/core/src/text.ts`
(copied unchanged as `text.ts`), against the rule "Every slug is a valid rule
id" (pattern: bounds).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.Slugify

open LHL LHL.WP LHL.Interp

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

/-! ## Checks against the tests

The rule's scenarios: "Fee is never negative and never exceeds the cap"
(after `toLowerCase`) gives "fee-never-negative-never-exceeds-cap"; "—"
(U+2014, which NFKD and `toLowerCase` keep) gives "rule".  Also: only stop
words keep them all; the 64-unit limit stops at the first word that does not
fit; `isRuleId` rejects a leading, trailing or doubled hyphen, a capital and a
65-unit id.  `post` accepts the scenario's result and rejects a doubled hyphen
and a 65-unit slug. -/

def codes (s : String) : List Int := s.toList.map (fun c => (c.toNat : Int))

def input (ts : List Int) : State :=
  mkEntry prog (vals [("n", ts.length)]) (arrs [("t", ts)])

/-- The slug `o[0..m)` and `ok` after running `main` on `ts`, or `none` on a fault. -/
def result (ts : List Int) : Option (List Int × Int) :=
  match runMain prog 20000 (input ts) [] with
  | .done (.ok e, _) => some ((e.state.arr "o").take (e.state.gv "m").toNat, e.state.gv "ok")
  | _ => none

set_option maxRecDepth 100000 in
example : result (codes "fee is never negative and never exceeds the cap") =
    some (codes "fee-never-negative-never-exceeds-cap", 1) := by decide
example : result [8212] = some (codes "rule", 1) := by decide
example : result (codes "the a, of it!") = some (codes "the-a-of-it", 1) := by decide
example : result [] = some (codes "rule", 1) := by decide
set_option maxRecDepth 100000 in
example : result (List.replicate 61 97 ++ codes " bb cc") =
    some (List.replicate 61 97 ++ codes "-bb", 1) := by decide
set_option maxRecDepth 100000 in
example : result (List.replicate 61 97 ++ codes " bbb c") = some (List.replicate 61 97, 1) := by decide

/-- `isRuleId` alone on `id`, from a state whose `o` holds `id`. -/
def ruleIdOf (id : List Int) : Option Int :=
  match run 2000 prog.table isRuleId.body
      { glob := ⟨vals [], arrs [("o", id ++ List.replicate 70 0)]⟩, loc := upd (fun _ => 0) "m" id.length }
      [] with
  | .done (.ok e, _) => e.retVal
  | _ => none

example : ruleIdOf (codes "fee-never-negative") = some 1 := by decide
example : ruleIdOf (codes "-fee") = some 0 := by decide
example : ruleIdOf (codes "fee-") = some 0 := by decide
example : ruleIdOf (codes "fee--cap") = some 0 := by decide
example : ruleIdOf (codes "Fee") = some 0 := by decide
example : ruleIdOf [] = some 0 := by decide
example : ruleIdOf (List.replicate 65 97) = some 0 := by decide
example : ruleIdOf (List.replicate 64 97) = some 1 := by decide

def final (ts os : List Int) (ok : Int) : State :=
  (((input ts).updGVar "m" os.length).updGVar "ok" ok).updArr "o" (os ++ List.replicate (64 - os.length) 0)

example : spec.post (input []) (.ok (final [] (codes "fee-cap") 1)) := by
  simp only [spec, RuleId, IsAlnum]; decide
example : ¬ spec.post (input []) (.ok (final [] (codes "fee--cap") 1)) := by
  simp only [spec, RuleId, IsAlnum]; decide
example : ¬ spec.post (input []) (.ok (final [] (List.replicate 65 97) 1)) := by
  simp only [spec, RuleId, IsAlnum]; decide

/-! ## Proof -/

theorem gs (l : List Int) (i k : Nat) (v : Int) (hi : i < l.length) :
    (l.set i v)[k]?.getD 0 = if i = k then v else l[k]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : i = k
  · subst h; simp [hi]
  · simp [h]

theorem alnum_ne (c : Int) (h : IsAlnum c) : c ≠ 45 := by unfold IsAlnum at h; omega

/-- A prefix of a slug: letters, digits and hyphens, a letter or digit first, no two
hyphens side by side. -/
@[irreducible] def Pre (xs : List Int) (p : Nat) : Prop :=
  (∀ k, k < p → IsAlnum (xs[k]?.getD 0) ∨ xs[k]?.getD 0 = 45) ∧
    (0 < p → IsAlnum (xs[0]?.getD 0)) ∧
    (∀ k, k + 1 < p → xs[k]?.getD 0 = 45 → xs[k + 1]?.getD 0 ≠ 45)

theorem pre_zero (xs : List Int) : Pre xs 0 := by
  unfold Pre
  exact ⟨fun k hk => absurd hk (by omega), fun h => absurd h (by omega),
    fun k hk => absurd hk (by omega)⟩

/-- Writing a letter or digit, or a hyphen after one, extends a prefix. -/
theorem pre_push (xs : List Int) (p : Nat) (v : Int) (hp : p < xs.length) (h : Pre xs p)
    (hv : IsAlnum v ∨ (v = 45 ∧ 0 < p ∧ IsAlnum (xs[p - 1]?.getD 0))) :
    Pre (xs.set p v) (p + 1) := by
  unfold Pre at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun k hk => ?_, fun _ => ?_, fun k hk hk45 => ?_⟩
  · rw [gs _ _ _ _ hp]
    by_cases e : p = k
    · rw [if_pos e]
      rcases hv with hv | ⟨hv, _, _⟩
      · exact Or.inl hv
      · exact Or.inr hv
    · rw [if_neg e]; exact h1 k (by omega)
  · rw [gs _ _ _ _ hp]
    by_cases e : p = 0
    · rw [if_pos e]
      rcases hv with hv | ⟨_, hp0, _⟩
      · exact hv
      · omega
    · rw [if_neg e]; exact h2 (by omega)
  · rw [gs _ _ _ _ hp] at hk45 ⊢
    by_cases e1 : p = k + 1
    · rw [if_pos e1]
      rw [if_neg (show ¬ p = k by omega)] at hk45
      rcases hv with hv | ⟨_, _, hprev⟩
      · exact alnum_ne _ hv
      · rw [show p - 1 = k by omega] at hprev
        exact absurd hk45 (alnum_ne _ hprev)
    · rw [if_neg e1]
      by_cases e2 : p = k
      · omega
      · rw [if_neg e2] at hk45; exact h3 k (by omega) hk45

theorem ruleId_of (xs : List Int) (m : Nat) (h : Pre xs m) (h0 : 0 < m) (h64 : m ≤ 64)
    (hl : IsAlnum (xs[m - 1]?.getD 0)) : RuleId xs m := by
  unfold Pre at h
  exact ⟨h0, h64, h.1, h.2.1 h0, hl, fun k _ hk => h.2.2 k hk⟩

theorem ruleId_rule (xs : List Int) (h : xs.length = 64) :
    RuleId ((((xs.set 0 114).set 1 117).set 2 108).set 3 101) 4 := by
  have a1 : IsAlnum 114 := by unfold IsAlnum; omega
  have a2 : IsAlnum 117 := by unfold IsAlnum; omega
  have a3 : IsAlnum 108 := by unfold IsAlnum; omega
  have a4 : IsAlnum 101 := by unfold IsAlnum; omega
  have p1 := pre_push xs 0 114 (by omega) (pre_zero xs) (Or.inl a1)
  have p2 := pre_push _ 1 117 (by simp [h]) p1 (Or.inl a2)
  have p3 := pre_push _ 2 108 (by simp [h]) p2 (Or.inl a3)
  have p4 := pre_push _ 3 101 (by simp [h]) p3 (Or.inl a4)
  refine ruleId_of _ 4 p4 (by omega) (by omega) ?_
  rw [show (4 : Nat) - 1 = 3 from rfl, gs _ _ _ _ (by simp [h]), if_pos rfl]
  exact a4

/-- The slug so far, `o[0..m)`, in the globals `γ`. -/
@[irreducible] def Inv (γ : GlobalState) : Prop :=
  0 ≤ γ.vars "m" ∧ γ.vars "m" ≤ 64 ∧ (γ.arrs "o").length = 64 ∧
    Pre (γ.arrs "o") (γ.vars "m").toNat ∧
    (0 < γ.vars "m" → IsAlnum ((γ.arrs "o")[(γ.vars "m" - 1).toNat]?.getD 0))

theorem inv_mk (γ : GlobalState) (h0 : 0 ≤ γ.vars "m") (h64 : γ.vars "m" ≤ 64)
    (ho : (γ.arrs "o").length = 64) (hp : Pre (γ.arrs "o") (γ.vars "m").toNat)
    (hl : 0 < γ.vars "m" → IsAlnum ((γ.arrs "o")[(γ.vars "m" - 1).toNat]?.getD 0)) : Inv γ := by
  unfold Inv; exact ⟨h0, h64, ho, hp, hl⟩

theorem inv_parts (γ : GlobalState) (h : Inv γ) :
    0 ≤ γ.vars "m" ∧ γ.vars "m" ≤ 64 ∧ (γ.arrs "o").length = 64 ∧
      Pre (γ.arrs "o") (γ.vars "m").toNat ∧
      (0 < γ.vars "m" → IsAlnum ((γ.arrs "o")[(γ.vars "m" - 1).toNat]?.getD 0)) := by
  unfold Inv at h; exact h

/-- The word `t[s..s+len)`: in bounds, not empty, letters and digits. -/
@[irreducible] def Word (t : List Int) (s len : Int) : Prop :=
  0 ≤ s ∧ 1 ≤ len ∧ s + len ≤ t.length ∧
    ∀ q, q < len.toNat → IsAlnum (t[s.toNat + q]?.getD 0)

theorem word_start (t : List Int) (i len : Int) (hl : len = 1) (hi : 0 ≤ i)
    (hit : i < t.length) (ha : IsAlnum (t[i.toNat]?.getD 0)) : Word t i len := by
  unfold Word
  refine ⟨hi, by omega, by omega, fun q hq => ?_⟩
  rw [show q = 0 by omega, Nat.add_zero]; exact ha

theorem word_ext (t : List Int) (s len i len' : Int) (h : Word t s len) (hi : s + len = i)
    (hit : i < t.length) (ha : IsAlnum (t[i.toNat]?.getD 0)) (hl : len' = len + 1) :
    Word t s len' := by
  unfold Word at h ⊢
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, by omega, by omega, fun q hq => ?_⟩
  by_cases e : q < len.toNat
  · exact h3 q e
  · rw [show s.toNat + q = i.toNat by omega]; exact ha

theorem word_bounds (t : List Int) (s len : Int) (h : Word t s len) :
    0 ≤ s ∧ 1 ≤ len ∧ s + len ≤ t.length := by
  unfold Word at h; exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem word_at (t : List Int) (s len : Int) (h : Word t s len) (q : Nat) (hq : q < len.toNat) :
    IsAlnum (t[s.toNat + q]?.getD 0) := by
  unfold Word at h; exact h.2.2.2 q hq

theorem word_congr (t t' : List Int) (s s' len len' : Int) (h : Word t s len) (ht : t' = t)
    (hs : s' = s) (hl : len' = len) : Word t' s' len' := by
  subst ht hs hl; exact h

def unitAtSpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ i.2.tail.headD 0 ∧
      i.2.tail.headD 0 = (i.1.arrs "t").length)
    fun i v γ' => γ' = i.1 ∧
      (v = 0 ∨ (i.2.headD 0 < i.2.tail.headD 0 ∧ v = (i.1.arrs "t")[(i.2.headD 0).toNat]?.getD 0))

def isStopSpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ 1 ≤ i.2.tail.headD 0 ∧
      i.2.headD 0 + i.2.tail.headD 0 ≤ (i.1.arrs "t").length)
    fun i _ γ' => γ' = i.1

def copySpec : Contract :=
  .void
    (fun i => Word (i.1.arrs "t") (i.2.headD 0) (i.2.tail.headD 0) ∧ 0 ≤ i.1.vars "m" ∧
      i.1.vars "m" + i.2.tail.headD 0 ≤ 64 ∧ (i.1.arrs "o").length = 64 ∧
      Pre (i.1.arrs "o") (i.1.vars "m").toNat)
    fun i γ' => Inv γ' ∧ γ'.arrs "t" = i.1.arrs "t"

def appendSpec : Contract :=
  .returning (fun i => Word (i.1.arrs "t") (i.2.headD 0) (i.2.tail.headD 0) ∧ Inv i.1)
    fun i _ γ' => Inv γ' ∧ γ'.arrs "t" = i.1.arrs "t"

def slugifySpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ ((i.1.arrs "t").length : Int) = i.2.headD 0 ∧
      (i.1.arrs "o").length = 64)
    fun _ v γ' => v = γ'.vars "m" ∧ 0 ≤ γ'.vars "m" ∧ (γ'.arrs "o").length = 64 ∧
      RuleId (γ'.arrs "o") (γ'.vars "m").toNat

def isRuleIdSpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ (i.1.arrs "o").length = 64 ∧
      RuleId (i.1.arrs "o") (i.2.headD 0).toNat)
    fun i v γ' => v = 1 ∧ γ' = i.1

def specs : List (PName × Contract) :=
  [("slugify", slugifySpec), ("unitAt", unitAtSpec), ("isStop", isStopSpec),
    ("append", appendSpec), ("copy", copySpec), ("isRuleId", isRuleIdSpec)]

/-! ### The small procedures -/

theorem body_unitAt :
    ProcWp (specContracts prog.table specs) unitAtSpec prog.table "unitAt" := by
  refine ⟨unitAt, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [i, n], _ =>
    obtain ⟨hi, hin, hn⟩ := hpre
    simp only [List.headD_cons, List.tail_cons] at hi hin hn
    simp only [unitAt, unitAtSpec]
    wp_if h
    · have hb : i.toNat < (γ.arrs "t").length := by omega
      wp_steps [hi, hb]
      wp_eval
      first | (right; exact ⟨by omega, rfl⟩) | simp_all | omega
    · wp_steps
      wp_eval

set_option maxHeartbeats 4000000 in
theorem body_isStop :
    ProcWp (specContracts prog.table specs) isStopSpec prog.table "isStop" := by
  refine ⟨isStop, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [s, len], _ =>
    obtain ⟨hs, hl, hb⟩ := hpre
    simp only [List.headD_cons, List.tail_cons] at hs hl hb
    have h0 : s.toNat < (γ.arrs "t").length := by omega
    simp only [isStop, isStopSpec, stopWord]
    wp_step [hs, h0]
    wp_step
    wp_step
    wp_if h2
    · have h1 : (s + 1).toNat < (γ.arrs "t").length := by omega
      have h1' : 0 ≤ s + 1 := by omega
      wp_step [h1, h1']
      wp_if h3
      · have h2' : (s + 2).toNat < (γ.arrs "t").length := by omega
        have h2'' : 0 ≤ s + 2 := by omega
        wp_step [h2', h2'']
        wp_step
        wp_if h4
        all_goals (wp_steps; wp_eval)
      · wp_step
        wp_step
        wp_if h4
        all_goals (wp_steps; wp_eval)
    · wp_step
      wp_if h3
      · exfalso; omega
      · wp_step
        wp_step
        wp_if h4
        all_goals (wp_steps; wp_eval)

/-! ### `copy`: the slug stays a valid prefix -/

def CopyI (γ : GlobalState) (s len m0 : Int) (τ : State) : Prop :=
  τ.lv "s" = s ∧ τ.lv "len" = len ∧ τ.arr "t" = γ.arrs "t" ∧ (τ.arr "o").length = 64 ∧
    0 ≤ τ.lv "k" ∧ τ.lv "k" ≤ len ∧ τ.gv "m" = m0 + τ.lv "k" ∧
    Pre (τ.arr "o") (τ.gv "m").toNat ∧
    (0 < τ.lv "k" → IsAlnum ((τ.arr "o")[(τ.gv "m" - 1).toNat]?.getD 0))

set_option maxHeartbeats 4000000 in
theorem body_copy : ProcWp (specContracts prog.table specs) copySpec prog.table "copy" := by
  refine ⟨copy, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [s, len], _ =>
    obtain ⟨hw, hm0, hm64, ho, hp⟩ := hpre
    simp only [List.headD_cons, List.tail_cons] at hw hm0 hm64 ho hp
    obtain ⟨hs, hl, hb⟩ := word_bounds _ _ _ hw
    simp only [copy, copySpec]
    wp_steps
    wp_while CopyI γ s len (γ.vars "m")
    case init =>
      wp_eval [CopyI]
      and_intros
      all_goals first | rfl | omega | assumption | (intro hx; exfalso; omega) | skip
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hsv, hlv, ht, hol, hk0, hkl, hm, hpg, hlast⟩ hg
      wp_eval at hsv hlv ht hol hk0 hkl hm hpg hlast hg
      have hmlt : (g.vars "m").toNat < (g.arrs "o").length := by rw [hol]; omega
      have hm0' : 0 ≤ g.vars "m" := by omega
      have hr0 : 0 ≤ l "s" + l "k" := by omega
      have hr : (l "s" + l "k").toNat < (g.arrs "t").length := by rw [ht]; omega
      have hv : IsAlnum ((g.arrs "t")[(l "s" + l "k").toNat]?.getD 0) := by
        rw [ht, show (l "s" + l "k").toNat = s.toNat + (l "k").toNat by omega]
        exact word_at _ _ _ hw _ (by omega)
      wp_steps [hmlt, hm0', hr0, hr]
      wp_eval [CopyI]
      and_intros
      all_goals first | rfl | omega | assumption | skip
      all_goals first
        | (simp [hol]; done)
        | (rw [show (g.vars "m" + 1).toNat = (g.vars "m").toNat + 1 by omega]
           exact pre_push _ _ _ hmlt hpg (Or.inl hv))
        | (intro _; simpa [hmlt] using hv)
        | (intro _
           rw [show (g.vars "m" + 1 - 1).toNat = (g.vars "m").toNat by omega, gs _ _ _ _ hmlt,
             if_pos rfl]
           exact hv)
    case exit =>
      rintro ⟨g, l⟩ ⟨hsv, hlv, ht, hol, hk0, hkl, hm, hpg, hlast⟩ hg
      wp_eval at hsv hlv ht hol hk0 hkl hm hpg hlast hg
      wp_eval
      refine ⟨inv_mk _ (by omega) (by omega) hol hpg (fun _ => hlast (by omega)), ht⟩

/-! ### `append`: one turn of the `for` loop -/

theorem ret_seq {F : ProcTable} {Γ : Contracts} {c : Cmd} {e : Expr} {v : Int}
    {Q : Exit → Prop} {σ : State} (he : evalExpr e σ = .ok v) (h : Q (.ret (some v) σ)) :
    WpD F Γ (.seq (.retv e) c) Q σ :=
  WpD.seq_wp (WpD.retv he h)

set_option maxHeartbeats 4000000 in
theorem body_append :
    ProcWp (specContracts prog.table specs) appendSpec prog.table "append" := by
  refine ⟨append, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [s, len], _ =>
    obtain ⟨hw, hinv⟩ := hpre
    simp only [List.headD_cons, List.tail_cons] at hw hinv
    obtain ⟨hs, hl, hb⟩ := word_bounds _ _ _ hw
    obtain ⟨hm0, hm64, ho, hp, hlast⟩ := inv_parts _ hinv
    simp only [append, appendSpec]
    wp_steps
    wp_if h1
    · wp_steps
      wp_if h2
      · refine ret_seq rfl ?_; wp_eval; exact hinv
      · wp_step
        wp_if h3
        · exfalso; omega
        · wp_step
          wp_call
          case pre =>
            wp_eval
            refine ⟨hw, by omega, by omega, ho, hp⟩
          case post =>
            intro γ₁ ⟨hinv1, ht1⟩
            wp_steps
            wp_eval
            exact ⟨hinv1, ht1⟩
    · wp_step
      wp_if h2
      · refine ret_seq rfl ?_; wp_eval; exact hinv
      · wp_step
        wp_if h3
        · have hmlt : (γ.vars "m").toNat < (γ.arrs "o").length := by rw [ho]; omega
          wp_steps [hmlt, hm0]
          wp_call
          case pre =>
            wp_eval
            refine ⟨hw, by omega, by omega, by simp [ho], ?_⟩
            rw [show (γ.vars "m" + 1).toNat = (γ.vars "m").toNat + 1 by omega]
            exact pre_push _ _ _ hmlt hp (Or.inr ⟨rfl, by omega,
              by rw [show (γ.vars "m").toNat - 1 = (γ.vars "m" - 1).toNat by omega]
                 exact hlast (by omega)⟩)
          case post =>
            intro γ₁ ⟨hinv1, ht1⟩
            wp_steps
            wp_eval
            exact ⟨hinv1, ht1⟩
        · exfalso; omega

/-! ### `isRuleId` accepts every valid rule id -/

def R (γ : GlobalState) (m : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "m" = m ∧ 0 ≤ τ.lv "i" ∧ τ.lv "i" ≤ m ∧
    (τ.lv "st" = 0 ∨ τ.lv "st" = 1) ∧
    (τ.lv "st" = 1 ↔ (0 < τ.lv "i" ∧ IsAlnum ((γ.arrs "o")[(τ.lv "i" - 1).toNat]?.getD 0)))

set_option maxHeartbeats 4000000 in
theorem body_isRuleId :
    ProcWp (specContracts prog.table specs) isRuleIdSpec prog.table "isRuleId" := by
  refine ⟨isRuleId, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [m], _ =>
    obtain ⟨hm0, ho, hr⟩ := hpre
    simp only [List.headD_cons] at hm0 ho hr
    obtain ⟨hpos, h64, hall, hfirst, hlast, hdd⟩ := hr
    simp only [isRuleId, isRuleIdSpec, alnum]
    wp_steps
    wp_while R γ m
    case init =>
      wp_eval [R]
      and_intros
      all_goals first | rfl | omega | skip
      all_goals simp
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hg, hmv, hi0, him, hst, hiff⟩ hgd
      wp_eval at hg hmv hi0 him hst hiff hgd
      subst g
      have hb : (l "i").toNat < (γ.arrs "o").length := by rw [ho]; omega
      wp_step [hi0, hb]
      wp_if ha
      · have ha' : IsAlnum ((γ.arrs "o")[(l "i").toNat]?.getD 0) := by unfold IsAlnum; omega
        wp_steps
        wp_eval [R]
        and_intros
        all_goals first | rfl | omega | skip
        all_goals first
          | exact ⟨by omega, by simpa using ha'⟩
          | (simp only [true_iff]; exact ⟨by omega, by simpa using ha'⟩)
          | (constructor <;> intro <;> first | rfl | exact ⟨by omega, by simpa using ha'⟩)
      · wp_if hd
        · wp_steps
          wp_eval [R]
          and_intros
          all_goals first | rfl | omega | skip
          all_goals first
            | (simp only [show l "i" + 1 - 1 = l "i" by omega]; unfold IsAlnum; omega)
            | (unfold IsAlnum; omega)
            | (simp; unfold IsAlnum; omega)
        · exfalso
          have hi : (l "i").toNat < m.toNat := by omega
          rcases hall _ hi with hal | h45
          · unfold IsAlnum at hal; omega
          · have hst1 : l "st" ≠ 1 := by
              rcases hd with h | h
              · exact absurd h45 h
              · exact h.2
            rcases (show l "i" = 0 ∨ 0 < l "i" by omega) with h0 | h0
            · rw [show (l "i").toNat = 0 by omega] at h45
              exact alnum_ne _ hfirst h45
            · have hprev : ¬ IsAlnum ((γ.arrs "o")[(l "i" - 1).toNat]?.getD 0) :=
                fun e => hst1 (hiff.2 ⟨h0, e⟩)
              rcases hall _ (show (l "i" - 1).toNat < m.toNat by omega) with hal | hp45
              · exact hprev hal
              · have := hdd _ (by omega) (by omega) hp45
                rw [show (l "i" - 1).toNat + 1 = (l "i").toNat by omega] at this
                exact this h45
    case exit =>
      rintro ⟨g, l⟩ ⟨hg, hmv, hi0, him, hst, hiff⟩ hgd
      wp_eval at hg hmv hi0 him hst hiff hgd
      subst g
      have hlast' : IsAlnum ((γ.arrs "o")[(l "i" - 1).toNat]?.getD 0) := by
        rw [show (l "i" - 1).toNat = m.toNat - 1 by omega]; exact hlast
      have hs1 : l "st" = 1 := hiff.2 ⟨by omega, hlast'⟩
      wp_if hf
      · wp_steps; wp_eval
      · exfalso; omega

/-! ### `slugify` -/

def S1 (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "n" = n ∧ 0 ≤ τ.lv "i" ∧ τ.lv "i" ≤ n + 1 ∧
    (τ.lv "inw" = 0 ∨ τ.lv "inw" = 1) ∧
    (τ.lv "inw" = 1 → 0 ≤ τ.lv "s" ∧ τ.lv "s" < τ.lv "i" ∧ τ.lv "i" ≤ n)

def S2 (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.arr "t" = γ.arrs "t" ∧ Inv τ.glob ∧ τ.lv "n" = n ∧ 0 ≤ τ.lv "i" ∧ τ.lv "i" ≤ n + 1 ∧
    (τ.lv "inw" = 0 ∨ τ.lv "inw" = 1) ∧
    (τ.lv "inw" = 1 → τ.lv "i" ≤ n ∧ Word (γ.arrs "t") (τ.lv "s") (τ.lv "i" - τ.lv "s"))

set_option maxHeartbeats 4000000 in
theorem body_slugify :
    ProcWp (specContracts prog.table specs) slugifySpec prog.table "slugify" := by
  refine ⟨slugify, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [n], _ =>
    obtain ⟨hn, htn, ho⟩ := hpre
    simp only [List.headD_cons] at hn htn ho
    simp only [slugify, slugifySpec, alnum]
    wp_steps
    wp_while S1 γ n
    case init =>
      wp_eval [S1]
      and_intros
      all_goals first | rfl | omega | (intro hx; exfalso; omega) | skip
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hg, hnv, hi0, hin, hinw, hw1⟩ hgd
      wp_eval at hg hnv hi0 hin hinw hw1 hgd
      subst g
      wp_call
      case pre => wp_eval; omega
      case post =>
        intro c γ₁ ⟨hγ₁, hc⟩
        try wp_eval at hγ₁
        try wp_eval at hc
        subst γ₁
        wp_if ha
        · have hlt : l "i" < l "n" := by rcases hc with hc | ⟨hc, _⟩ <;> omega
          wp_if h0
          all_goals
            wp_steps
            wp_eval [S1]
            and_intros
            all_goals first | rfl | omega | (intro hx; omega) | skip
        · wp_if h1
          · wp_call
            case pre => wp_eval; omega
            case post =>
              intro r γ₂ hγ₂
              try wp_eval at hγ₂
              subst γ₂
              wp_if hr
              all_goals
                wp_steps
                wp_eval [S1]
                and_intros
                all_goals first | rfl | omega | (intro hx; omega) | skip
          · wp_steps
            wp_eval [S1]
            and_intros
            all_goals first | rfl | omega | (intro hx; omega) | skip
    case exit =>
      rintro ⟨g, l⟩ ⟨hg, hnv, hi0, hin, hinw, hw1⟩ hgd
      wp_eval at hg hnv hi0 hin hinw hw1 hgd
      subst g
      wp_steps
      wp_while S2 γ n
      case init =>
        wp_eval [S2]
        and_intros
        all_goals first | rfl | omega | (intro hx; exfalso; omega) | skip
        all_goals
          refine inv_mk _ ?_ ?_ ?_ ?_ ?_
          all_goals (try wp_eval)
          all_goals first | omega | exact ho | exact pre_zero _ | skip
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨g, l⟩ ⟨ht, hinv, hnv, hi0, hin, hinw, hw1⟩ hgd
        wp_eval at ht hinv hnv hi0 hin hinw hw1 hgd
        wp_call
        case pre => wp_eval; rw [ht]; omega
        case post =>
          intro c γ₁ ⟨hγ₁, hc⟩
          try wp_eval at hγ₁
          try wp_eval at hc
          subst γ₁
          wp_if ha
          · obtain ⟨hlt, hcv⟩ : l "i" < l "n" ∧ c = (g.arrs "t")[(l "i").toNat]?.getD 0 := by
              rcases hc with hc | h
              · exfalso; omega
              · exact h
            have hca : IsAlnum ((γ.arrs "t")[(l "i").toNat]?.getD 0) := by
              rw [← ht, ← hcv]; unfold IsAlnum; omega
            have hit : l "i" < ((γ.arrs "t").length : Int) := by omega
            wp_if h0
            · wp_steps
              wp_eval [S2]
              and_intros
              all_goals first | rfl | omega | assumption | skip
              all_goals first
                | exact word_start _ _ _ (by omega) hi0 hit hca
                | (intro _; exact ⟨by omega, word_start _ _ _ (by omega) hi0 hit hca⟩)
                | exact hinv
            · wp_steps
              wp_eval [S2]
              and_intros
              all_goals first | rfl | omega | assumption | skip
              all_goals first
                | (have hw := (hw1 (by omega)).2
                   obtain ⟨hs0, _, _⟩ := word_bounds _ _ _ hw
                   exact word_ext _ _ _ _ _ hw (by omega) hit hca (by omega))
                | (intro _
                   have hw := (hw1 (by omega)).2
                   obtain ⟨hs0, _, _⟩ := word_bounds _ _ _ hw
                   exact ⟨by omega, word_ext _ _ _ _ _ hw (by omega) hit hca (by omega)⟩)
                | exact hinv
          · wp_if h1
            · have hw := (hw1 h1).2
              obtain ⟨hs0, hl1, hsl⟩ := word_bounds _ _ _ hw
              wp_call
              case pre => wp_eval; rw [ht]; omega
              case post =>
                intro r γ₂ hγ₂
                try wp_eval at hγ₂
                subst γ₂
                wp_if hcond
                · wp_call
                  case pre =>
                    wp_eval
                    exact ⟨word_congr _ _ _ _ _ _ hw ht rfl rfl, hinv⟩
                  case post =>
                    intro d γ₃ ⟨hinv3, ht3⟩
                    wp_steps
                    wp_eval [S2]
                    and_intros
                    all_goals first | rfl | omega | assumption | (intro hx; omega) | skip
                    all_goals first | (rw [ht3, ht]) | exact hinv3
                · wp_steps
                  wp_eval [S2]
                  and_intros
                  all_goals first | rfl | omega | assumption | (intro hx; omega) | skip
            · wp_steps
              wp_eval [S2]
              and_intros
              all_goals first | rfl | omega | assumption | (intro hx; omega) | skip
      case exit =>
        rintro ⟨g, l⟩ ⟨ht, hinv, hnv, hi0, hin, hinw, hw1⟩ hgd
        wp_eval at ht hinv hnv hi0 hin hinw hw1 hgd
        obtain ⟨hm0, hm64, ho', hp, hlast⟩ := inv_parts _ hinv
        wp_if hm
        · wp_steps [ho']
          wp_eval
          refine ⟨by simp [ho'], ?_⟩
          exact ruleId_rule _ ho'
        · wp_steps
          wp_eval
          refine ⟨by omega, ho', ruleId_of _ _ hp (by omega) (by omega) ?_⟩
          rw [show (g.vars "m").toNat - 1 = (g.vars "m" - 1).toNat by omega]
          exact hlast (by omega)

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_slugify
  · split at hs
    · cases hs; subst_vars; exact body_unitAt
    · split at hs
      · cases hs; subst_vars; exact body_isStop
      · split at hs
        · cases hs; subst_vars; exact body_append
        · split at hs
          · cases hs; subst_vars; exact body_copy
          · split at hs
            · cases hs; subst_vars; exact body_isRuleId
            · cases hs

/-! ## The theorem -/

theorem slugify_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have ht := hlen "t"
  have ho := hlen "o"
  simp [prog, findSize, evalExpr] at ht ho
  simp only [spec] at hpre
  wp_eval at hpre
  have hti : ((contents ⟨"t"⟩).length : Int) = gv ⟨"n"⟩ := by
    rw [ht]; exact Int.toNat_of_nonneg hpre
  simp only [main]
  wp_call
  case pre => wp_eval; exact ⟨hpre, hti, ho⟩
  case post =>
    intro v γ₁ ⟨hv, hm0, ho1, hrid⟩
    wp_call
    case pre => wp_eval; exact ⟨hm0, ho1, hrid⟩
    case post =>
      intro v2 γ₂ ⟨hv2, hγ₂⟩
      try wp_eval at hv2
      try wp_eval at hγ₂
      subst hv2 hγ₂
      wp_steps
      simp only [spec]
      wp_eval
      exact ⟨hm0, hrid⟩

end Leadline.Slugify
