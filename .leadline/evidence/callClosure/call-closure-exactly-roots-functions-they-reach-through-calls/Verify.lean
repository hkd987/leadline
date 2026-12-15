/-
Leadline run: `callClosure` in `packages/core/src/symbols.ts` (copied unchanged
as `symbols.ts`), against the rule "The call closure is exactly the roots and the
functions they reach through calls" (pattern: bounds).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.CallClosure

open LHL LHL.WP LHL.Interp

/-! ## Encoding

Function ids are compared only as strings (`Assumes: function ids are
compared as opaque strings`): as keys of the `Set` and the `Map`, and by
`.sort()`.  So the `m` distinct ids that occur are the codes `0..m-1`,
numbered in the order `.sort()` puts them (UTF-16 code units), and two ids are
equal exactly when their codes are.

`roots` is the global array `roots` (length `r`).  `calls` is a table of
slices: the callees of code `v`, `calls.get(v)`, are `adj[off[v]..off[v+1])`,
an empty slice when `v` is not a key (`?? []`); `e` callees in all.

`seen` is a global array of `m` flags, 1 for a member: `new Set()` is all 0
(`pre`), `seen.has(next)` is `seen[next] == 1` and `seen.add(next)` is
`seen[next] := 1`.  `pending` is the stack `st[0..sp)` in a global array of
`r + e` slots: it starts as a copy of `roots`, `pending.pop()` is
`sp := sp - 1` and a read of `st[sp]` (`undefined`, which ends the loop, when
`sp` is 0: an id is a string, never `undefined`), and `pending.push(...xs)`
pushes the callees one by one, in order.  The result `[...seen].sort()` is the
members of `seen` in increasing code order, written to `out[0..len)`. -/

def main : Proc where
  params := []
  locals := ["q", "sp", "next", "j", "hi", "k", "o"]
  body :=
    "q" ::= 0 ;;
    WHILE (V "q" <? G "r") (A "st" (V "q") ::= A "roots" (V "q") ;; "q" ::= V "q" + 1) ;;
    "sp" ::= G "r" ;;
    WHILE (V "sp" >? 0)
      ("sp" ::= V "sp" - 1 ;; "next" ::= A "st" (V "sp") ;;
        WHEN (A "seen" (V "next") !=? 1)
          (A "seen" (V "next") ::= 1 ;;
            "j" ::= A "off" (V "next") ;; "hi" ::= A "off" (V "next" + 1) ;;
            WHILE (V "j" <? V "hi")
              (A "st" (V "sp") ::= A "adj" (V "j") ;; "sp" ::= V "sp" + 1 ;; "j" ::= V "j" + 1))) ;;
    "k" ::= 0 ;; "o" ::= 0 ;;
    WHILE (V "k" <? G "m")
      (WHEN (A "seen" (V "k") ==? 1) (A "out" (V "o") ::= V "k" ;; "o" ::= V "o" + 1) ;;
        "k" ::= V "k" + 1) ;;
    G "len" ::= V "o"

def prog : Program where
  ints := ["m", "r", "e", "len"]
  arrays := [("roots", G "r"), ("off", G "m" + 1), ("adj", G "e"), ("seen", G "m"),
    ("st", G "r" + G "e"), ("out", G "m")]
  procs := [("main", main)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "The call closure is exactly the roots and the functions they reach
through calls".  `Assumes: function ids are compared as opaque strings`.

The functions the roots reach through calls are the smallest set that holds
every root and every function that one of its members calls.  A set of codes
is a natural number `S`, bit `c` for code `c` (`Closed σ S`: `S` holds the roots
and is closed under calls).

`pre`: the sizes are at least 0, the slices are well formed (`off` rises
from 0 to `e`), every root and callee is a code, and `seen` starts empty.
`post`: `out[0..len)` is strictly increasing (sorted, each id once), holds
codes, holds every root, holds every callee of each of its members, and holds
only members of every closed set: it is exactly the smallest closed set. -/

/-- The set `S` (bit `c` for code `c`) holds every root and every callee of its members. -/
def Closed (σ : State) (S : Nat) : Prop :=
  (∀ q : Nat, q < (σ.gv "r").toNat → S.testBit ((σ.arr "roots").getD q 0).toNat) ∧
    ∀ v : Nat, v < (σ.gv "m").toNat → S.testBit v →
      ∀ j : Nat, j < (σ.gv "e").toNat → (σ.arr "off").getD v 0 ≤ j →
        (j : Int) < (σ.arr "off").getD (v + 1) 0 → S.testBit ((σ.arr "adj").getD j 0).toNat

/-- Code `c` is in the result `out[0..len)`. -/
def InOut (τ : State) (c : Int) : Prop :=
  ∃ i : Nat, i < (τ.gv "len").toNat ∧ (τ.arr "out").getD i 0 = c

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "m" ∧ 0 ≤ σ.gv "r" ∧ 0 ≤ σ.gv "e" ∧
    (σ.arr "off").getD 0 0 = 0 ∧ (σ.arr "off").getD (σ.gv "m").toNat 0 = σ.gv "e" ∧
    (∀ v : Nat, v < (σ.gv "m").toNat → (σ.arr "off").getD v 0 ≤ (σ.arr "off").getD (v + 1) 0) ∧
    (∀ q : Nat, q < (σ.gv "r").toNat →
      0 ≤ (σ.arr "roots").getD q 0 ∧ (σ.arr "roots").getD q 0 < σ.gv "m") ∧
    (∀ j : Nat, j < (σ.gv "e").toNat →
      0 ≤ (σ.arr "adj").getD j 0 ∧ (σ.arr "adj").getD j 0 < σ.gv "m") ∧
    (∀ v : Nat, v < (σ.gv "m").toNat → (σ.arr "seen").getD v 0 = 0)
  post := fun σ e =>
    0 ≤ e.state.gv "len" ∧
    (∀ i : Nat, i < (e.state.gv "len").toNat → ∀ i₀ : Nat, i₀ < i →
      (e.state.arr "out").getD i₀ 0 < (e.state.arr "out").getD i 0) ∧
    (∀ i : Nat, i < (e.state.gv "len").toNat →
      0 ≤ (e.state.arr "out").getD i 0 ∧ (e.state.arr "out").getD i 0 < σ.gv "m") ∧
    (∀ q : Nat, q < (σ.gv "r").toNat → InOut e.state ((σ.arr "roots").getD q 0)) ∧
    (∀ i : Nat, i < (e.state.gv "len").toNat → ∀ j : Nat, j < (σ.gv "e").toNat →
      (σ.arr "off").getD ((e.state.arr "out").getD i 0).toNat 0 ≤ j →
      (j : Int) < (σ.arr "off").getD (((e.state.arr "out").getD i 0).toNat + 1) 0 →
      InOut e.state ((σ.arr "adj").getD j 0)) ∧
    (∀ S : Nat, S < 2 ^ (σ.gv "m").toNat → Closed σ S →
      ∀ i : Nat, i < (e.state.gv "len").toNat → S.testBit ((e.state.arr "out").getD i 0).toNat)

/-! ## Checks against the tests

The rule's scenario: the calls `a -> b, b -> c, c -> b, d -> a` (codes `a` 0,
`b` 1, `c` 2, `d` 3); the closure of `a` is `a, b, c`.  Also: from `d` all
four, no roots nothing, a repeated root once, a function without calls
itself, and a self-call with repeated callees.  `post` accepts the scenario's
result and rejects one that misses `c` and one that adds `d`. -/

instance (σ : State) (S : Nat) : Decidable (Closed σ S) := by unfold Closed; exact inferInstance
instance (τ : State) (c : Int) : Decidable (InOut τ c) := by unfold InOut; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by unfold spec; exact inferInstance

def offsets (ls : List (List Int)) : List Int :=
  (((ls.map List.length).scanl (fun a b => a + b) (0 : Nat)).map (fun x : Nat => (x : Int)))

/-- The callees of each code `0..m-1`, one list per code, and the roots. -/
def input (calls : List (List Int)) (roots : List Int) : State :=
  mkEntry prog (vals [("m", calls.length), ("r", roots.length), ("e", calls.flatten.length)])
    (arrs [("roots", roots), ("off", offsets calls), ("adj", calls.flatten)])

/-- `out[0..len)` after running `main`, or `none` on a fault. -/
def result (calls : List (List Int)) (roots : List Int) : Option (List Int) :=
  match runMain prog 5000 (input calls roots) [] with
  | .done (.ok e, _) => some ((e.state.arr "out").take (e.state.gv "len").toNat)
  | _ => none

def chain : List (List Int) := [[1], [2], [1], [0]]

example : result chain [0] = some [0, 1, 2] := by decide
example : result chain [3] = some [0, 1, 2, 3] := by decide
example : result chain [] = some [] := by decide
example : result chain [2, 2] = some [1, 2] := by decide
example : result [[], []] [1] = some [1] := by decide
example : result [[0, 0, 1], [1]] [0] = some [0, 1] := by decide

example : spec.post (input chain [0])
    (.ok (((input chain [0]).updGVar "len" 3).updArr "out" [0, 1, 2, 0])) := by decide
example : ¬ spec.post (input chain [0])
    (.ok (((input chain [0]).updGVar "len" 2).updArr "out" [0, 1, 0, 0])) := by decide
example : ¬ spec.post (input chain [0])
    (.ok (((input chain [0]).updGVar "len" 4).updArr "out" [0, 1, 2, 3])) := by decide

/-! ## Proof -/

theorem gs (l : List Int) (i k : Nat) (v : Int) (hi : i < l.length) :
    (l.set i v)[k]?.getD 0 = if i = k then v else l[k]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : i = k
  · subst h; simp [hi]
  · simp [h]

/-! ### Lists -/

/-- `st[0..q)` is a copy of `rs[0..q)`. -/
def Copied (st rs : List Int) (q : Int) : Prop :=
  ∀ p : Nat, p < q.toNat → st[p]?.getD 0 = rs[p]?.getD 0

theorem copied_push (st rs : List Int) (q : Int) (h0 : 0 ≤ q) (hl : q.toNat < st.length)
    (h : Copied st rs q) : Copied (st.set q.toNat (rs[q.toNat]?.getD 0)) rs (q + 1) := by
  intro p hp
  rw [gs _ _ _ _ hl]
  by_cases e : q.toNat = p
  · rw [if_pos e, e]
  · rw [if_neg e]; exact h p (by omega)

/-- The callees of the codes below `n` that `s` marks: the pushes `s` has paid for. -/
def W (s off : List Int) : Nat → Int
  | 0 => 0
  | v + 1 => W s off v + (if s[v]?.getD 0 = 1 then off[v + 1]?.getD 0 - off[v]?.getD 0 else 0)

theorem w_zero (s off : List Int) (n : Nat) (h : ∀ v, v < n → s[v]?.getD 0 = 0) :
    W s off n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (fun v hv => h v (by omega))
    have h2 := h n (by omega)
    simp only [W, h1, h2]
    simp

theorem w_le (s off : List Int) (n : Nat)
    (h : ∀ v, v < n → off[v]?.getD 0 ≤ off[v + 1]?.getD 0) :
    W s off n ≤ off[n]?.getD 0 - off[0]?.getD 0 := by
  induction n with
  | zero => simp only [W]; omega
  | succ n ih =>
    have h1 := ih (fun v hv => h v (by omega))
    have h2 := h n (by omega)
    simp only [W]
    split <;> omega

theorem w_set (s off : List Int) (x : Nat) (hx : x < s.length) (h1 : ¬ s[x]?.getD 0 = 1)
    (n : Nat) :
    W (s.set x 1) off n =
      W s off n + (if x < n then off[x + 1]?.getD 0 - off[x]?.getD 0 else 0) := by
  induction n with
  | zero => simp only [W]; simp
  | succ n ih =>
    simp only [W, ih, gs _ _ _ _ hx]
    rcases Nat.lt_trichotomy x n with hlt | heq | hgt
    · have h2 : x ≠ n := by omega
      have h3 : x < n + 1 := by omega
      simp only [hlt, h2, h3, if_true, if_false]
      omega
    · subst heq
      have h3 : ¬ x < x := Nat.lt_irrefl x
      have h4 : x < x + 1 := Nat.lt_succ_self x
      simp only [h3, h4, h1, if_true, if_false, eq_self_iff_true]
      all_goals omega
    · have h2 : ¬ x < n := by omega
      have h3 : x ≠ n := by omega
      have h4 : ¬ x < n + 1 := by omega
      simp only [h2, h3, h4, if_true, if_false]
      omega

theorem off_mono (o : List Int) (m : Nat) (h : ∀ v, v < m → o[v]?.getD 0 ≤ o[v + 1]?.getD 0) :
    ∀ a b : Nat, a ≤ b → b ≤ m → o[a]?.getD 0 ≤ o[b]?.getD 0 := by
  intro a b hab hbm
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Int.le_refl _
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le hab with h1 | h1
    · have := ih (by omega) (by omega); have := h b (by omega); omega
    · subst h1; exact Int.le_refl _

/-- The inputs, as `pre` gives them, with the lengths of their arrays. -/
def Inp (rt off adj : List Int) (m r e : Int) : Prop :=
  0 ≤ m ∧ 0 ≤ r ∧ 0 ≤ e ∧ off[0]?.getD 0 = 0 ∧ off[m.toNat]?.getD 0 = e ∧
    (∀ v : Nat, v < m.toNat → off[v]?.getD 0 ≤ off[v + 1]?.getD 0) ∧
    (∀ q : Nat, q < r.toNat → 0 ≤ rt[q]?.getD 0 ∧ rt[q]?.getD 0 < m) ∧
    (∀ j : Nat, j < e.toNat → 0 ≤ adj[j]?.getD 0 ∧ adj[j]?.getD 0 < m) ∧
    rt.length = r.toNat ∧ off.length = (m + 1).toNat ∧ adj.length = e.toNat

theorem off_bounds {rt off adj : List Int} {m r e : Int} (h : Inp rt off adj m r e) (v : Nat)
    (hv : v < m.toNat) :
    0 ≤ off[v]?.getD 0 ∧ off[v]?.getD 0 ≤ off[v + 1]?.getD 0 ∧ off[v + 1]?.getD 0 ≤ e := by
  obtain ⟨-, -, -, h0, hm, hmono, -⟩ := h
  have a := off_mono off m.toNat hmono 0 v (by omega) (by omega)
  have b := off_mono off m.toNat hmono (v + 1) m.toNat (by omega) (Nat.le_refl _)
  have c := hmono v hv
  rw [h0] at a
  rw [hm] at b
  exact ⟨a, c, b⟩

theorem w_bound {rt off adj : List Int} {m r e : Int} (h : Inp rt off adj m r e) (s : List Int) :
    W s off m.toNat ≤ e := by
  obtain ⟨-, -, -, h0, hm, hmono, -⟩ := h
  have := w_le s off m.toNat hmono
  rw [hm, h0] at this
  omega

/-! ### The stack and the set -/

/-- `c` is on the stack `st[0..sp)`. -/
def OnSt (st : List Int) (sp c : Int) : Prop := ∃ q : Nat, q < sp.toNat ∧ st[q]?.getD 0 = c

theorem onst_pop (st : List Int) (sp c : Int) (h0 : 0 < sp) (h : OnSt st sp c) :
    OnSt st (sp - 1) c ∨ c = st[(sp - 1).toNat]?.getD 0 := by
  obtain ⟨q, hq, hc⟩ := h
  by_cases e : q < (sp - 1).toNat
  · exact Or.inl ⟨q, e, hc⟩
  · right; rw [← hc, show q = (sp - 1).toNat by omega]

theorem onst_push (st : List Int) (sp a c : Int) (h0 : 0 ≤ sp) (hl : sp.toNat < st.length)
    (h : OnSt st sp c) : OnSt (st.set sp.toNat a) (sp + 1) c := by
  obtain ⟨q, hq, hc⟩ := h
  refine ⟨q, by omega, ?_⟩
  rw [gs _ _ _ _ hl, if_neg (show ¬ sp.toNat = q by omega)]
  exact hc

theorem onst_top (st : List Int) (sp a : Int) (h0 : 0 ≤ sp) (hl : sp.toNat < st.length) :
    OnSt (st.set sp.toNat a) (sp + 1) a :=
  ⟨sp.toNat, by omega, by rw [gs _ _ _ _ hl, if_pos rfl]⟩

theorem set_self (s : List Int) (x : Nat) (hx : x < s.length) : (s.set x 1)[x]?.getD 0 = 1 := by
  rw [gs _ _ _ _ hx, if_pos rfl]

theorem set_mono (s : List Int) (x c : Nat) (hx : x < s.length) (h : s[c]?.getD 0 = 1) :
    (s.set x 1)[c]?.getD 0 = 1 := by
  rw [gs _ _ _ _ hx]
  by_cases e : x = c
  · rw [if_pos e]
  · rw [if_neg e]; exact h

theorem set_other (s : List Int) (x c : Nat) (hx : x < s.length) (h : x ≠ c) :
    (s.set x 1)[c]?.getD 0 = s[c]?.getD 0 := by
  rw [gs _ _ _ _ hx, if_neg h]

/-- `Closed` on the arrays. -/
def ClosedL (rt off adj : List Int) (m r e : Int) (S : Nat) : Prop :=
  (∀ q : Nat, q < r.toNat → S.testBit (rt[q]?.getD 0).toNat) ∧
    ∀ v : Nat, v < m.toNat → S.testBit v →
      ∀ j : Nat, j < e.toNat → off[v]?.getD 0 ≤ j → (j : Int) < off[v + 1]?.getD 0 →
        S.testBit (adj[j]?.getD 0).toNat

theorem closed_conv (σ : State) (S : Nat) (h : Closed σ S) :
    ClosedL (σ.arr "roots") (σ.arr "off") (σ.arr "adj") (σ.gv "m") (σ.gv "r") (σ.gv "e") S := by
  simpa only [Closed, ClosedL, List.getD_eq_getElem?_getD] using h

/-- Completeness so far: every root, and every callee of a member of `s`, is in `s` or on the
stack, except the callees of `nx` from slot `jx` on, which are being pushed. -/
@[irreducible] def Compl (rt off adj : List Int) (m r e : Int) (s st : List Int) (sp nx jx : Int) : Prop :=
  (∀ q : Nat, q < r.toNat →
    s[(rt[q]?.getD 0).toNat]?.getD 0 = 1 ∨ OnSt st sp (rt[q]?.getD 0)) ∧
    ∀ v : Nat, v < m.toNat → s[v]?.getD 0 = 1 →
      ∀ j : Nat, j < e.toNat → off[v]?.getD 0 ≤ j → (j : Int) < off[v + 1]?.getD 0 →
        ((v : Int) = nx ∧ jx ≤ j) ∨ s[(adj[j]?.getD 0).toNat]?.getD 0 = 1 ∨
          OnSt st sp (adj[j]?.getD 0)

/-- Soundness so far: the members of `s` and the stack lie in every closed set. -/
def Sound (rt off adj : List Int) (m r e : Int) (s st : List Int) (sp : Int) : Prop :=
  ∀ S : Nat, ClosedL rt off adj m r e S →
    (∀ v : Nat, v < m.toNat → s[v]?.getD 0 = 1 → S.testBit v) ∧
      ∀ q : Nat, q < sp.toNat → S.testBit (st[q]?.getD 0).toNat

/-- The stack holds codes. -/
def StOk (m : Int) (st : List Int) (sp : Int) : Prop :=
  ∀ q : Nat, q < sp.toNat → 0 ≤ st[q]?.getD 0 ∧ st[q]?.getD 0 < m

theorem compl_init {rt off adj : List Int} {m r e : Int} {s st : List Int}
    (hz : ∀ v : Nat, v < m.toNat → s[v]?.getD 0 = 0) (hst : Copied st rt r) :
    Compl rt off adj m r e s st r (-1) 0 := by
  unfold Compl
  exact ⟨fun q hq => Or.inr ⟨q, hq, hst q hq⟩,
    fun v hv hsv => absurd hsv (by rw [hz v hv]; decide)⟩

theorem sound_init {rt off adj : List Int} {m r e : Int} {s st : List Int}
    (hz : ∀ v : Nat, v < m.toNat → s[v]?.getD 0 = 0) (hst : Copied st rt r) :
    Sound rt off adj m r e s st r := fun S hS =>
  ⟨fun v hv hsv => absurd hsv (by rw [hz v hv]; decide),
    fun q hq => by rw [hst q hq]; exact hS.1 q hq⟩

theorem stok_init {rt : List Int} {m r : Int} {st : List Int} (hst : Copied st rt r)
    (hr : ∀ q : Nat, q < r.toNat → 0 ≤ rt[q]?.getD 0 ∧ rt[q]?.getD 0 < m) : StOk m st r :=
  fun q hq => by rw [hst q hq]; exact hr q hq

theorem stok_pop {m : Int} {st : List Int} {sp : Int} (h : StOk m st sp) : StOk m st (sp - 1) :=
  fun q hq => h q (by omega)

theorem stok_push {m : Int} {st : List Int} {sp a : Int} (h0 : 0 ≤ sp)
    (hl : sp.toNat < st.length) (h : StOk m st sp) (ha0 : 0 ≤ a) (ham : a < m) :
    StOk m (st.set sp.toNat a) (sp + 1) := by
  intro q hq
  rw [gs _ _ _ _ hl]
  by_cases e : sp.toNat = q
  · rw [if_pos e]; exact ⟨ha0, ham⟩
  · rw [if_neg e]; exact h q (by omega)

theorem compl_pop_seen {rt off adj : List Int} {m r e : Int} {s st : List Int} {sp : Int}
    (h0 : 0 < sp) (hc : Compl rt off adj m r e s st sp (-1) 0)
    (hs : s[(st[(sp - 1).toNat]?.getD 0).toNat]?.getD 0 = 1) :
    Compl rt off adj m r e s st (sp - 1) (-1) 0 := by
  unfold Compl at hc ⊢
  obtain ⟨hr, he⟩ := hc
  refine ⟨fun q hq => ?_, fun v hv hsv j hj hlo hhi => ?_⟩
  · rcases hr q hq with h | h
    · exact Or.inl h
    · rcases onst_pop _ _ _ h0 h with h' | h'
      · exact Or.inr h'
      · left; rw [h']; exact hs
  · rcases he v hv hsv j hj hlo hhi with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases onst_pop _ _ _ h0 h with h' | h'
      · exact Or.inr (Or.inr h')
      · right; left; rw [h']; exact hs

theorem compl_pop_new {rt off adj : List Int} {m r e : Int} {s st : List Int} {sp : Int}
    (h0 : 0 < sp) (hc : Compl rt off adj m r e s st sp (-1) 0)
    (hn0 : 0 ≤ st[(sp - 1).toNat]?.getD 0) (hx : (st[(sp - 1).toNat]?.getD 0).toNat < s.length) :
    Compl rt off adj m r e (s.set (st[(sp - 1).toNat]?.getD 0).toNat 1) st (sp - 1)
      (st[(sp - 1).toNat]?.getD 0) (off[(st[(sp - 1).toNat]?.getD 0).toNat]?.getD 0) := by
  unfold Compl at hc ⊢
  obtain ⟨hr, he⟩ := hc
  refine ⟨fun q hq => ?_, fun v hv hsv j hj hlo hhi => ?_⟩
  · rcases hr q hq with h | h
    · exact Or.inl (set_mono _ _ _ hx h)
    · rcases onst_pop _ _ _ h0 h with h' | h'
      · exact Or.inr h'
      · left; rw [h']; exact set_self _ _ hx
  · by_cases e : (st[(sp - 1).toNat]?.getD 0).toNat = v
    · left; refine ⟨by omega, ?_⟩; rw [e]; exact hlo
    · rw [set_other _ _ _ hx e] at hsv
      rcases he v hv hsv j hj hlo hhi with h | h | h
      · exfalso; omega
      · exact Or.inr (Or.inl (set_mono _ _ _ hx h))
      · rcases onst_pop _ _ _ h0 h with h' | h'
        · exact Or.inr (Or.inr h')
        · right; left; rw [h']; exact set_self _ _ hx

theorem sound_pop_seen {rt off adj : List Int} {m r e : Int} {s st : List Int} {sp : Int}
    (h : Sound rt off adj m r e s st sp) : Sound rt off adj m r e s st (sp - 1) := by
  intro S hS
  obtain ⟨h1, h2⟩ := h S hS
  exact ⟨h1, fun q hq => h2 q (by omega)⟩

theorem sound_pop_new {rt off adj : List Int} {m r e : Int} {s st : List Int} {sp : Int}
    (h0 : 0 < sp) (h : Sound rt off adj m r e s st sp)
    (hx : (st[(sp - 1).toNat]?.getD 0).toNat < s.length) :
    Sound rt off adj m r e (s.set (st[(sp - 1).toNat]?.getD 0).toNat 1) st (sp - 1) := by
  intro S hS
  obtain ⟨h1, h2⟩ := h S hS
  refine ⟨fun v hv hsv => ?_, fun q hq => h2 q (by omega)⟩
  by_cases e : (st[(sp - 1).toNat]?.getD 0).toNat = v
  · rw [← e]; exact h2 (sp - 1).toNat (by omega)
  · rw [set_other _ _ _ hx e] at hsv; exact h1 v hv hsv

theorem compl_push {rt off adj : List Int} {m r e : Int} {s st : List Int} {sp nx j : Int}
    (h0 : 0 ≤ sp) (hl : sp.toNat < st.length) (hj0 : 0 ≤ j)
    (hc : Compl rt off adj m r e s st sp nx j) :
    Compl rt off adj m r e s (st.set sp.toNat (adj[j.toNat]?.getD 0)) (sp + 1) nx (j + 1) := by
  unfold Compl at hc ⊢
  obtain ⟨hr, he⟩ := hc
  refine ⟨fun q hq => ?_, fun v hv hsv jj hjj hlo hhi => ?_⟩
  · rcases hr q hq with h | h
    · exact Or.inl h
    · exact Or.inr (onst_push _ _ _ _ h0 hl h)
  · rcases he v hv hsv jj hjj hlo hhi with h | h | h
    · by_cases e : jj = j.toNat
      · right; right; rw [e]; exact onst_top _ _ _ h0 hl
      · left; exact ⟨h.1, by omega⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (onst_push _ _ _ _ h0 hl h))

theorem sound_push {rt off adj : List Int} {m r e : Int} {s st : List Int} {sp nx j : Int}
    (h0 : 0 ≤ sp) (hl : sp.toNat < st.length) (hn0 : 0 ≤ nx) (hnm : nx < m)
    (hsn : s[nx.toNat]?.getD 0 = 1) (hj0 : 0 ≤ j) (hje : j < e)
    (hlo : off[nx.toNat]?.getD 0 ≤ j) (hhi : j < off[nx.toNat + 1]?.getD 0)
    (h : Sound rt off adj m r e s st sp) :
    Sound rt off adj m r e s (st.set sp.toNat (adj[j.toNat]?.getD 0)) (sp + 1) := by
  intro S hS
  obtain ⟨h1, h2⟩ := h S hS
  refine ⟨h1, fun q hq => ?_⟩
  rw [gs _ _ _ _ hl]
  by_cases e : sp.toNat = q
  · rw [if_pos e]
    have hnS := h1 nx.toNat (by omega) hsn
    exact hS.2 nx.toNat (by omega) hnS j.toNat (by omega) (by omega) (by omega)
  · rw [if_neg e]; exact h2 q (by omega)

theorem compl_close {rt off adj : List Int} {m r e : Int} {s st : List Int} {sp nx jx : Int}
    (hn0 : 0 ≤ nx) (hjx : off[nx.toNat + 1]?.getD 0 ≤ jx)
    (hc : Compl rt off adj m r e s st sp nx jx) : Compl rt off adj m r e s st sp (-1) 0 := by
  unfold Compl at hc ⊢
  obtain ⟨hr, he⟩ := hc
  refine ⟨hr, fun v hv hsv j hj hlo hhi => ?_⟩
  rcases he v hv hsv j hj hlo hhi with h | h | h
  · exfalso
    obtain ⟨hv', hj'⟩ := h
    have : v = nx.toNat := by omega
    subst this
    omega
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem compl_done {rt off adj : List Int} {m r e : Int} {s st : List Int} {sp : Int}
    (h : sp ≤ 0) (hc : Compl rt off adj m r e s st sp (-1) 0) :
    (∀ q : Nat, q < r.toNat → s[(rt[q]?.getD 0).toNat]?.getD 0 = 1) ∧
      ∀ v : Nat, v < m.toNat → s[v]?.getD 0 = 1 →
        ∀ j : Nat, j < e.toNat → off[v]?.getD 0 ≤ j → (j : Int) < off[v + 1]?.getD 0 →
          s[(adj[j]?.getD 0).toNat]?.getD 0 = 1 := by
  unfold Compl at hc
  obtain ⟨hr, he⟩ := hc
  have hno : ∀ c, ¬ OnSt st sp c := fun c ⟨q, hq, _⟩ => by omega
  refine ⟨fun q hq => (hr q hq).resolve_right (hno _), fun v hv hsv j hj hlo hhi => ?_⟩
  rcases he v hv hsv j hj hlo hhi with h | h | h
  · exfalso; omega
  · exact h
  · exact absurd h (hno _)

/-! ### The result -/

/-- `out[0..o)` is the members of `s` below `k`, in increasing order. -/
@[irreducible] def Emit (s out : List Int) (o k : Int) : Prop :=
  (∀ i : Nat, i < o.toNat → ∀ i₀ : Nat, i₀ < i → out[i₀]?.getD 0 < out[i]?.getD 0) ∧
    (∀ i : Nat, i < o.toNat →
      0 ≤ out[i]?.getD 0 ∧ out[i]?.getD 0 < k ∧ s[(out[i]?.getD 0).toNat]?.getD 0 = 1) ∧
    (∀ v : Nat, (v : Int) < k → s[v]?.getD 0 = 1 → ∃ i : Nat, i < o.toNat ∧ out[i]?.getD 0 = v)

theorem emit_init (s out : List Int) : Emit s out 0 0 := by
  unfold Emit
  exact ⟨fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
    fun v hv => absurd hv (by omega)⟩

theorem emit_push (s out : List Int) (o k : Int) (ho : 0 ≤ o) (hl : o.toNat < out.length)
    (hk : 0 ≤ k) (hs : s[k.toNat]?.getD 0 = 1) (h : Emit s out o k) :
    Emit s (out.set o.toNat k) (o + 1) (k + 1) := by
  unfold Emit at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi i₀ hi₀ => ?_, fun i hi => ?_, fun v hv hsv => ?_⟩
  · rw [gs _ _ _ _ hl, gs _ _ _ _ hl]
    by_cases e : o.toNat = i
    · rw [if_pos e, if_neg (show ¬ o.toNat = i₀ by omega)]
      exact (h2 i₀ (by omega)).2.1
    · rw [if_neg e, if_neg (show ¬ o.toNat = i₀ by omega)]
      exact h1 i (by omega) i₀ hi₀
  · rw [gs _ _ _ _ hl]
    by_cases e : o.toNat = i
    · rw [if_pos e]
      exact ⟨hk, by omega, hs⟩
    · rw [if_neg e]
      obtain ⟨a, b, c⟩ := h2 i (by omega)
      exact ⟨a, by omega, c⟩
  · by_cases e : (v : Int) = k
    · refine ⟨o.toNat, by omega, ?_⟩
      rw [gs _ _ _ _ hl, if_pos rfl]
      exact e.symm
    · obtain ⟨i, hi, hv'⟩ := h3 v (by omega) hsv
      refine ⟨i, by omega, ?_⟩
      rw [gs _ _ _ _ hl, if_neg (show ¬ o.toNat = i by omega)]
      exact hv'

theorem emit_skip (s out : List Int) (o k : Int) (hk : 0 ≤ k) (hs : ¬ s[k.toNat]?.getD 0 = 1)
    (h : Emit s out o k) : Emit s out o (k + 1) := by
  unfold Emit at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i hi => ?_, fun v hv hsv => ?_⟩
  · obtain ⟨a, b, c⟩ := h2 i hi
    exact ⟨a, by omega, c⟩
  · by_cases e : (v : Int) = k
    · exfalso; apply hs; rw [show k.toNat = v by omega]; exact hsv
    · exact h3 v (by omega) hsv

/-! ### Loop invariants -/

/-- `pending = [...roots]`. -/
def CInv (γ : GlobalState) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "roots" = γ.arrs "roots" ∧ τ.arr "off" = γ.arrs "off" ∧
    τ.arr "adj" = γ.arrs "adj" ∧ τ.arr "seen" = γ.arrs "seen" ∧
    (τ.arr "st").length = (γ.vars "r" + γ.vars "e").toNat ∧
    (τ.arr "out").length = (γ.vars "m").toNat ∧
    0 ≤ τ.lv "q" ∧ τ.lv "q" ≤ γ.vars "r" ∧ Copied (τ.arr "st") (τ.arr "roots") (τ.lv "q")

/-- The traversal: the stack fits, holds codes, and `seen` and the stack are complete and sound. -/
def WInv (γ : GlobalState) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "roots" = γ.arrs "roots" ∧ τ.arr "off" = γ.arrs "off" ∧
    τ.arr "adj" = γ.arrs "adj" ∧
    (τ.arr "st").length = (γ.vars "r" + γ.vars "e").toNat ∧
    (τ.arr "seen").length = (γ.vars "m").toNat ∧ (τ.arr "out").length = (γ.vars "m").toNat ∧
    0 ≤ τ.lv "sp" ∧ τ.lv "sp" ≤ γ.vars "r" + W (τ.arr "seen") (τ.arr "off") (γ.vars "m").toNat ∧
    StOk (γ.vars "m") (τ.arr "st") (τ.lv "sp") ∧
    Compl (τ.arr "roots") (τ.arr "off") (τ.arr "adj") (γ.vars "m") (γ.vars "r") (γ.vars "e")
      (τ.arr "seen") (τ.arr "st") (τ.lv "sp") (-1) 0 ∧
    Sound (τ.arr "roots") (τ.arr "off") (τ.arr "adj") (γ.vars "m") (γ.vars "r") (γ.vars "e")
      (τ.arr "seen") (τ.arr "st") (τ.lv "sp")

/-- Pushing the callees of `nx`, now a member of `s`. -/
def IInv (γ : GlobalState) (s : List Int) (nx : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "roots" = γ.arrs "roots" ∧ τ.arr "off" = γ.arrs "off" ∧
    τ.arr "adj" = γ.arrs "adj" ∧ τ.arr "seen" = s ∧
    (τ.arr "st").length = (γ.vars "r" + γ.vars "e").toNat ∧
    s.length = (γ.vars "m").toNat ∧ (τ.arr "out").length = (γ.vars "m").toNat ∧
    0 ≤ nx ∧ nx < γ.vars "m" ∧ s[nx.toNat]?.getD 0 = 1 ∧
    τ.lv "hi" = (τ.arr "off")[nx.toNat + 1]?.getD 0 ∧
    (τ.arr "off")[nx.toNat]?.getD 0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ τ.lv "hi" ∧ 0 ≤ τ.lv "sp" ∧
    τ.lv "sp" + (τ.lv "hi" - τ.lv "j") ≤ γ.vars "r" + W s (τ.arr "off") (γ.vars "m").toNat ∧
    StOk (γ.vars "m") (τ.arr "st") (τ.lv "sp") ∧
    Compl (τ.arr "roots") (τ.arr "off") (τ.arr "adj") (γ.vars "m") (γ.vars "r") (γ.vars "e")
      s (τ.arr "st") (τ.lv "sp") nx (τ.lv "j") ∧
    Sound (τ.arr "roots") (τ.arr "off") (τ.arr "adj") (γ.vars "m") (γ.vars "r") (γ.vars "e")
      s (τ.arr "st") (τ.lv "sp")

/-- Writing out the members of `s` in order. -/
def OInv (γ : GlobalState) (s : List Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "seen" = s ∧ (τ.arr "out").length = (γ.vars "m").toNat ∧
    0 ≤ τ.lv "k" ∧ τ.lv "k" ≤ γ.vars "m" ∧ 0 ≤ τ.lv "o" ∧ τ.lv "o" ≤ τ.lv "k" ∧
    Emit s (τ.arr "out") (τ.lv "o") (τ.lv "k")

/-! ## The theorem -/

set_option maxHeartbeats 8000000 in
theorem callClosure_ok : Holds spec prog := by
  refine holds_of_specs (specs := []) (fun p s hs => by simp [specOf] at hs)
    ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have lroots := hlen "roots"
  have loff := hlen "off"
  have ladj := hlen "adj"
  have lseen := hlen "seen"
  have lst := hlen "st"
  have lout := hlen "out"
  simp [prog, findSize, evalExpr, IntBinOp.apply] at lroots loff ladj lseen lst lout
  simp only [spec] at hpre
  wp_eval at hpre
  obtain ⟨hm0, hr0, he0, hoff0, hoffm, hmono, hroots, hadj, hseen0⟩ := hpre
  try simp only [List.getD_eq_getElem?_getD] at hoff0 hoffm hmono hroots hadj hseen0
  have hinp : Inp (contents "roots") (contents "off") (contents "adj") (gv "m") (gv "r") (gv "e") :=
    ⟨hm0, hr0, he0, hoff0, hoffm, hmono, hroots, hadj, lroots, loff, ladj⟩
  simp only [main]
  wp_steps
  wp_while CInv ⟨gv, contents⟩
  case init =>
    wp_eval [CInv]
    and_intros
    all_goals first | rfl | omega | assumption | (unfold Copied; intro p hp; omega) | skip
  case guard => intro τ _; wp_eval
  case body =>
    rintro ⟨⟨gv1, ga1⟩, l1⟩ ⟨hv1, hro1, hof1, had1, hse1, hstl1, houtl1, hq0, hqr, hcp⟩ hguard1
    wp_eval at hv1 hro1 hof1 had1 hse1 hstl1 houtl1 hq0 hqr hcp hguard1
    obtain rfl : gv = gv1 := hv1.symm
    have hb1 : (l1 "q").toNat < (ga1 "roots").length := by
      rw [hro1, lroots]
      first | omega | exact (Int.toNat_lt_toNat (by omega)).2 hguard1
    have hb2 : (l1 "q").toNat < (ga1 "st").length := by omega
    wp_steps [hq0, hb1, hb2]
    wp_eval [CInv]
    and_intros
    all_goals first | rfl | omega | assumption | (simp only [List.length_set]; omega) | skip
    all_goals exact copied_push _ _ _ hq0 hb2 hcp
  case exit =>
    rintro ⟨⟨gv1, ga1⟩, l1⟩ ⟨hv1, hro1, hof1, had1, hse1, hstl1, houtl1, hq0, hqr, hcp⟩ hguard1
    wp_eval at hv1 hro1 hof1 had1 hse1 hstl1 houtl1 hq0 hqr hcp hguard1
    obtain rfl : gv = gv1 := hv1.symm
    have hq : l1 "q" = gv "r" := by omega
    rw [hq] at hcp
    have hz : ∀ v : Nat, v < (gv "m").toNat → (ga1 "seen")[v]?.getD 0 = 0 :=
      fun v hv => by rw [hse1]; exact hseen0 v hv
    have hinp1 : Inp (ga1 "roots") (ga1 "off") (ga1 "adj") (gv "m") (gv "r") (gv "e") := by
      rw [hro1, hof1, had1]; exact hinp
    wp_steps
    wp_while WInv ⟨gv, contents⟩
    case init =>
      wp_eval [WInv]
      and_intros
      all_goals first | rfl | omega | assumption | skip
      all_goals first
        | (rw [hse1]; omega)
        | (rw [w_zero _ _ _ hz]; omega)
        | exact stok_init hcp hinp1.2.2.2.2.2.2.1
        | exact compl_init hz hcp
        | exact sound_init hz hcp
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨⟨gv2, ga2⟩, l2⟩ ⟨hv2, hro2, hof2, had2, hstl2, hsel2, houtl2, hsp0, hspW, hstok,
        hcompl, hsound⟩ hguard2
      wp_eval at hv2 hro2 hof2 had2 hstl2 hsel2 houtl2 hsp0 hspW hstok hcompl hsound hguard2
      obtain rfl : gv = gv2 := hv2.symm
      have hinp2 : Inp (ga2 "roots") (ga2 "off") (ga2 "adj") (gv "m") (gv "r") (gv "e") := by
        rw [hro2, hof2, had2]; exact hinp
      have hWb := w_bound hinp2 (ga2 "seen")
      have hsp1 : 0 ≤ l2 "sp" - 1 := by omega
      have hb : (l2 "sp" - 1).toNat < (ga2 "st").length := by omega
      have hnx := hstok (l2 "sp" - 1).toNat (by omega)
      have hb2 : ((ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0).toNat < (ga2 "seen").length := by
        omega
      have hoffl : (ga2 "off").length = (gv "m" + 1).toNat := hinp2.2.2.2.2.2.2.2.2.2.1
      wp_step
      wp_step [hsp1, hb]
      wp_if h
      · have h' : ¬ (ga2 "seen")[((ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0).toNat]?.getD 0 = 1 := by
          first | exact h | exact h.2 | exact h.2.2 | exact h.1
        have hx1 : ((ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0 + 1).toNat =
            ((ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0).toNat + 1 := by omega
        have hb3 : ((ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0).toNat < (ga2 "off").length := by
          omega
        have hb4 : ((ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0 + 1).toNat < (ga2 "off").length := by
          omega
        have hX1 : 0 ≤ (ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0 + 1 := by omega
        have hob := off_bounds hinp2 ((ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0).toNat (by omega)
        have hWs := w_set (ga2 "seen") (ga2 "off") _ hb2 h' (gv "m").toNat
        rw [if_pos (show ((ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0).toNat < (gv "m").toNat by omega)]
          at hWs
        wp_steps [hnx.1, hb2, hb3, hX1, hb4]
        try rw [hx1]
        wp_while IInv ⟨gv, contents⟩ ((ga2 "seen").set ((ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0).toNat 1) ((ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0)
        case init =>
          wp_eval [IInv]
          and_intros
          all_goals first | rfl | omega | assumption | (simp only [List.length_set]; omega) | skip
          all_goals first
            | exact set_self _ _ hb2
            | (rw [hx1])
            | (rw [hx1]; omega)
            | (rw [hWs]; omega)
            | (rw [hWs, hx1]; omega)
            | exact stok_pop hstok
            | exact compl_pop_new hguard2 hcompl hnx.1 hb2
            | exact sound_pop_new hguard2 hsound hb2
        case guard => intro τ _; wp_eval
        case body =>
          rintro ⟨⟨gv3, ga3⟩, l3⟩ ⟨hv3, hro3, hof3, had3, hse3, hstl3, hsl3, houtl3, hn03, hnm3,
            hsn3, hhi3, hlo3, hjhi3, hsp03, hspW3, hstok3, hcompl3, hsound3⟩ hguard3
          wp_eval at hv3 hro3 hof3 had3 hse3 hstl3 hsl3 houtl3 hn03 hnm3 hhi3 hlo3 hjhi3 hsp03 hspW3 hstok3 hcompl3 hsound3 hguard3
          obtain rfl : gv = gv3 := hv3.symm
          have hinp3 : Inp (ga3 "roots") (ga3 "off") (ga3 "adj") (gv "m") (gv "r") (gv "e") := by
            rw [hro3, hof3, had3]; exact hinp
          have hob3 := off_bounds hinp3 ((ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0).toNat (by omega)
          have hWb3 := w_bound hinp3
            ((ga2 "seen").set ((ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0).toNat 1)
          have hadjr := hinp3.2.2.2.2.2.2.2.1
          have hadjl : (ga3 "adj").length = (gv "e").toNat := hinp3.2.2.2.2.2.2.2.2.2.2
          have hj0 : 0 ≤ l3 "j" := by omega
          have hje : l3 "j" < gv "e" := by omega
          have hb5 : (l3 "j").toNat < (ga3 "adj").length := by omega
          have hb6 : (l3 "sp").toNat < (ga3 "st").length := by omega
          wp_steps [hj0, hb5, hsp03, hb6]
          wp_eval [IInv]
          and_intros
          all_goals first | rfl | omega | assumption | (simp only [List.length_set]; omega) | skip
          all_goals first
            | exact stok_push hsp03 hb6 hstok3 (hadjr _ (by omega)).1 (hadjr _ (by omega)).2
            | exact compl_push hsp03 hb6 hj0 hcompl3
            | exact sound_push hsp03 hb6 hn03 hnm3 hsn3 hj0 hje (by omega) (by omega) hsound3
        case exit =>
          rintro ⟨⟨gv3, ga3⟩, l3⟩ ⟨hv3, hro3, hof3, had3, hse3, hstl3, hsl3, houtl3, hn03, hnm3,
            hsn3, hhi3, hlo3, hjhi3, hsp03, hspW3, hstok3, hcompl3, hsound3⟩ hguard3
          wp_eval at hv3 hro3 hof3 had3 hse3 hstl3 hsl3 houtl3 hn03 hnm3 hhi3 hlo3 hjhi3 hsp03 hspW3 hstok3 hcompl3 hsound3 hguard3
          obtain rfl : gv = gv3 := hv3.symm
          try wp_steps
          wp_eval [WInv]
          and_intros
          all_goals first | rfl | omega | assumption | skip
          all_goals first
            | (rw [hse3]; omega)
            | (rw [hse3]; exact hsl3)
            | (rw [hse3]; simp only [List.length_set]; omega)
            | (rw [hse3]; exact hstok3)
            | (rw [hse3]; exact compl_close hn03 (by omega) hcompl3)
            | (rw [hse3]; exact hsound3)
            | exact compl_close hn03 (by omega) hcompl3
      · have h' : (ga2 "seen")[((ga2 "st")[(l2 "sp" - 1).toNat]?.getD 0).toNat]?.getD 0 = 1 := by
          first | exact h | exact h.2 | exact h.2.2 | exact h.1
        wp_steps
        wp_eval [WInv]
        and_intros
        all_goals first | rfl | omega | assumption | skip
        all_goals first
          | exact stok_pop hstok
          | exact compl_pop_seen hguard2 hcompl h'
          | exact sound_pop_seen hsound
      all_goals first | omega | (wp_eval; omega)
    case exit =>
      rintro ⟨⟨gv2, ga2⟩, l2⟩ ⟨hv2, hro2, hof2, had2, hstl2, hsel2, houtl2, hsp0, hspW, hstok,
        hcompl, hsound⟩ hguard2
      wp_eval at hv2 hro2 hof2 had2 hstl2 hsel2 houtl2 hsp0 hspW hstok hcompl hsound hguard2
      obtain rfl : gv = gv2 := hv2.symm
      have hdone := compl_done (by omega) hcompl
      rw [hro2, hof2, had2] at hdone hsound
      wp_steps
      wp_while OInv ⟨gv, contents⟩ (ga2 "seen")
      case init =>
        wp_eval [OInv]
        and_intros
        all_goals first | rfl | omega | assumption | exact emit_init _ _ | skip
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨⟨gv4, ga4⟩, l4⟩ ⟨hv4, hse4, houtl4, hk0, hkm, ho0, hok, hemit⟩ hguard4
        wp_eval at hv4 hse4 houtl4 hk0 hkm ho0 hok hemit hguard4
        obtain rfl : gv = gv4 := hv4.symm
        have hb7 : (l4 "k").toNat < (ga4 "seen").length := by rw [hse4]; omega
        have hb8 : (l4 "o").toNat < (ga4 "out").length := by omega
        wp_if h4
        · have h4' : (ga4 "seen")[(l4 "k").toNat]?.getD 0 = 1 := by
            first | exact h4 | exact h4.2 | exact h4.2.2 | exact h4.1
          rw [hse4] at h4'
          wp_steps [ho0, hb8]
          wp_eval [OInv]
          and_intros
          all_goals first | rfl | omega | assumption | (simp only [List.length_set]; omega) | skip
          all_goals exact emit_push _ _ _ _ ho0 hb8 hk0 h4' hemit
        · have h4' : ¬ (ga4 "seen")[(l4 "k").toNat]?.getD 0 = 1 := by
            first | exact h4 | exact h4.2 | exact h4.2.2 | exact h4.1
          rw [hse4] at h4'
          wp_steps
          wp_eval [OInv]
          and_intros
          all_goals first | rfl | omega | assumption | skip
          all_goals exact emit_skip _ _ _ _ hk0 h4' hemit
        all_goals first | omega | (wp_eval; omega)
      case exit =>
        rintro ⟨⟨gv4, ga4⟩, l4⟩ ⟨hv4, hse4, houtl4, hk0, hkm, ho0, hok, hemit⟩ hguard4
        wp_eval at hv4 hse4 houtl4 hk0 hkm ho0 hok hemit hguard4
        obtain rfl : gv = gv4 := hv4.symm
        have hk : l4 "k" = gv "m" := by omega
        rw [hk] at hemit
        unfold Emit at hemit
        obtain ⟨he1, he2, he3⟩ := hemit
        wp_steps
        simp only [spec, InOut]
        wp_eval
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · omega
        · intro i hi i₀ hi₀
          exact he1 i (by omega) i₀ hi₀
        · intro i hi
          obtain ⟨a, b, -⟩ := he2 i (by omega)
          exact ⟨a, b⟩
        · intro q hq
          have hroot := hdone.1 q hq
          obtain ⟨hq0, hqm⟩ := hroots q hq
          obtain ⟨i, hi, hiv⟩ := he3 ((contents "roots")[q]?.getD 0).toNat (by omega) hroot
          exact ⟨i, by omega, by rw [hiv]; omega⟩
        · intro i hi j hj hlo hhi
          obtain ⟨a, b, c⟩ := he2 i (by omega)
          have hcal := hdone.2 ((ga4 "out")[i]?.getD 0).toNat (by omega) c j hj hlo hhi
          obtain ⟨j0, jm⟩ := hadj j hj
          obtain ⟨i', hi', hiv'⟩ := he3 _ (by omega) hcal
          exact ⟨i', by omega, by rw [hiv']; omega⟩
        · intro S hS hC i hi
          obtain ⟨a, b, c⟩ := he2 i (by omega)
          exact (hsound S (closed_conv _ _ hC)).1 _ (by omega) c

end Leadline.CallClosure
