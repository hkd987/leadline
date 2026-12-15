/-
Leadline run: `assess` in `packages/core/src/state.ts` (copied unchanged as
`state.ts`; it calls `ruleKey` in `packages/core/src/gherkin.ts`, copied
unchanged as `gherkin.ts`), against the rule "Every rule and every entry
without a rule is assessed exactly once" (pattern: conservation).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.Assess

open LHL LHL.WP LHL.Interp

/-! ## Encoding

The rule speaks of which keys are assessed and how often, so an assessment is
its key.  A key is the string `ruleKey` builds, `${symbol}#${ruleId}`; `assess`
only compares keys for equality (the `Map` lookups) and with `<` and `>` (the
sort), so each key is an integer, ordered as the strings are.

The input is in global arrays: `rk`, the keys of the `nr` rules, and `ek`, the
keys of the `ne` entries, in input order.  `new Map(entries.map(…))` holds
every entry, in order, since no two entries share a key; `del[j]` (0 at the
start) marks entry `j` deleted from it.  `find` is `entries.get(key)`: the
index of the entry with this key still in the map, or -1.

The rule loop pushes each rule's key onto `out` (its length is the global `m`)
and deletes its entry from the map; the second loop pushes the key of each
entry left in the map, in insertion order; `sortKeys` is the sort, by key.
The sort is an insertion sort: since no two assessments share a key, every
sort by this comparator gives the same order.  The inner loop's condition,
`q > 0 && out[q-1] > out[q]`, is evaluated in its body, with the flag `go`.

Each assessment's `state`, `rule`, `entry` and `reasons`, and the `current`
and `rechecks` maps they come from, are not encoded: they never change which
key is pushed, and `classifyEntry`, `staleReasons` and the map reads that
compute them return without fault. -/

def find : Proc where
  params := ["key"]
  locals := ["j", "r"]
  body :=
    "j" ::= 0 ;;
    "r" ::= -1 ;;
    WHILE (V "r" ==? -1 &&? V "j" <? G "ne") (
      WHEN (A "ek" (V "j") ==? V "key" &&? A "del" (V "j") ==? 0) ("r" ::= V "j") ;;
      "j" ::= V "j" + 1) ;;
    RETURN (V "r")

def sortKeys : Proc where
  params := []
  locals := ["p", "q", "go", "x", "y"]
  body :=
    "p" ::= 1 ;;
    WHILE (V "p" <? G "m") (
      "q" ::= V "p" ;;
      "go" ::= 1 ;;
      WHILE (V "go" ==? 1) (
        IF (V "q" >? 0)
          ("x" ::= A "out" (V "q" - 1) ;;
           "y" ::= A "out" (V "q") ;;
           IF (V "x" >? V "y")
             ("out" ⟦V "q" - 1⟧ ::= V "y" ;;
              "out" ⟦V "q"⟧ ::= V "x" ;;
              "q" ::= V "q" - 1)
             ("go" ::= 0))
          ("go" ::= 0)) ;;
      "p" ::= V "p" + 1)

def main : Proc where
  params := []
  locals := ["i", "j", "f"]
  body :=
    G "m" ::= 0 ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? G "nr") (
      "f" ::= CALL "find" [A "rk" (V "i")] ;;
      WHEN (V "f" >=? 0) ("del" ⟦V "f"⟧ ::= 1) ;;
      "out" ⟦G "m"⟧ ::= A "rk" (V "i") ;;
      G "m" ::= G "m" + 1 ;;
      "i" ::= V "i" + 1) ;;
    "j" ::= 0 ;;
    WHILE (V "j" <? G "ne") (
      WHEN (A "del" (V "j") ==? 0) ("out" ⟦G "m"⟧ ::= A "ek" (V "j") ;; G "m" ::= G "m" + 1) ;;
      "j" ::= V "j" + 1) ;;
    CALL "sortKeys" []

def prog : Program where
  ints := ["nr", "ne", "m"]
  arrays := [("rk", G "nr"), ("ek", G "ne"), ("del", G "ne"), ("out", G "nr" + G "ne")]
  procs := [("main", main), ("find", find), ("sortKeys", sortKeys)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Every rule and every entry without a rule is assessed exactly once".
`Assumes: no two rules share a key, and no two entries share a key`.
`Assumes: hashes are compared as opaque strings`.

`pre`: the rule keys are distinct, and so are the entry keys; the map's
deletion marks start at 0.  `post`, over the `m` assessments' keys: each
rule's key appears exactly once; each entry's key that is no rule's appears
exactly once; and every key that appears is a rule's or an entry's. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "nr" ∧ 0 ≤ σ.gv "ne" ∧
    (σ.arr "rk").Nodup ∧ (σ.arr "ek").Nodup ∧ ∀ x ∈ σ.arr "del", x = 0
  post := fun σ e =>
    (∀ k ∈ σ.arr "rk", ((e.state.arr "out").take (e.state.gv "m").toNat).count k = 1) ∧
    (∀ k ∈ σ.arr "ek", k ∉ σ.arr "rk" →
      ((e.state.arr "out").take (e.state.gv "m").toNat).count k = 1) ∧
    (∀ k ∈ (e.state.arr "out").take (e.state.gv "m").toNat, k ∈ σ.arr "rk" ∨ k ∈ σ.arr "ek")


/-! ## Checks against the tests

The rule's scenario: rules "fee#a" (1) and "fee#b" (2), and evidence for
"fee#b" (2) and "old#c" (3), give the assessments "fee#a", "fee#b" and
"old#c", in that order.  The interpreter runs the encoding on it and on a case
the sort reorders, and `post` accepts the scenario's keys and rejects a
missing, a repeated and a foreign key. -/

def input (rk ek : List Int) : State :=
  mkEntry prog (vals [("nr", rk.length), ("ne", ek.length)])
    (arrs [("rk", rk), ("ek", ek), ("del", ek.map fun _ => 0),
      ("out", (rk ++ ek).map fun _ => 0)])

/-- The `m` keys assessed, after running `main`, or `none` on a fault. -/
def result (rk ek : List Int) : Option (List Int) :=
  match runMain prog 1000 (input rk ek) [] with
  | .done (.ok e, _) => some ((e.state.arr "out").take (e.state.gv "m").toNat)
  | _ => none

example : result [1, 2] [2, 3] = some [1, 2, 3] := by decide
example : result [5, 1] [9, 1, 0] = some [0, 1, 5, 9] := by decide
example : result [] [4, 2] = some [2, 4] := by decide
example : result [3] [] = some [3] := by decide
example : spec.post (input [1, 2] [2, 3])
    (.ok (((input [1, 2] [2, 3]).updArr "out" [1, 2, 3, 0]).updGVar "m" 3)) := by
  simp only [spec]; decide
example : ¬ spec.post (input [1, 2] [2, 3])
    (.ok (((input [1, 2] [2, 3]).updArr "out" [1, 2, 0, 0]).updGVar "m" 2)) := by
  simp only [spec]; decide
example : ¬ spec.post (input [1, 2] [2, 3])
    (.ok (((input [1, 2] [2, 3]).updArr "out" [1, 2, 2, 3]).updGVar "m" 4)) := by
  simp only [spec]; decide
example : ¬ spec.post (input [1, 2] [2, 3])
    (.ok (((input [1, 2] [2, 3]).updArr "out" [1, 2, 3, 7]).updGVar "m" 4)) := by
  simp only [spec]; decide

/-! ## Proof

Lists first: what one step of each loop does to the keys pushed so far, and
what the counts of the final keys are.  Then `find`, `sortKeys` and `main`,
each by its loop invariants. -/

/-- The keys of `l` that are no rule's, in order. -/
def unmatched (rk l : List Int) : List Int := l.filter fun k => decide (k ∉ rk)

theorem take_succ_getD (l : List Int) (n : Nat) (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l[n]?.getD 0] := by
  rw [List.take_add_one]; simp [List.getElem?_eq_getElem h]

theorem take_set_succ (l : List Int) (n : Nat) (x : Int) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  rw [take_succ_getD _ n (by simpa using h), List.take_set_of_le (Nat.le_refl n),
    LHL.Lib.getD_set_self h]

theorem getD_ne_of_nodup (l : List Int) (h : l.Nodup) (a b : Nat) (ha : a < l.length)
    (hb : b < l.length) (hne : a ≠ b) : l[a]?.getD 0 ≠ l[b]?.getD 0 := by
  rw [LHL.Lib.getD_eq_getElem ha, LHL.Lib.getD_eq_getElem hb]
  intro heq
  exact hne ((List.Nodup.getElem_inj h).mp heq)

/-- The rule loop's deletion marks, when `find` found entry `f`. -/
theorem del_found (RK EK del : List Int) (he : EK.Nodup) (i f : Nat) (hi : i < RK.length)
    (hf : f < EK.length) (hkey : EK[f]?.getD 0 = RK[i]?.getD 0)
    (hinv : ∀ j, j < EK.length → (del[j]?.getD 0 = 0 ↔ EK[j]?.getD 0 ∉ RK.take i))
    (hdl : f < del.length) :
    ∀ j, j < EK.length → ((del.set f 1)[j]?.getD 0 = 0 ↔ EK[j]?.getD 0 ∉ RK.take (i + 1)) := by
  intro j hj
  rw [take_succ_getD RK i hi]
  simp only [List.mem_append, List.mem_singleton, not_or]
  by_cases hjf : j = f
  · subst hjf; rw [LHL.Lib.getD_set_self hdl]; simp [hkey]
  · rw [LHL.Lib.getD_set_ne (Ne.symm hjf), hinv j hj]
    have hne : EK[j]?.getD 0 ≠ RK[i]?.getD 0 := hkey ▸ getD_ne_of_nodup EK he j f hj hf hjf
    simp [hne]

/-- The rule loop's deletion marks, when `find` found no entry. -/
theorem del_notfound (RK EK del : List Int) (i : Nat) (hi : i < RK.length)
    (hnf : ∀ j, j < EK.length → EK[j]?.getD 0 = RK[i]?.getD 0 → del[j]?.getD 0 ≠ 0)
    (hinv : ∀ j, j < EK.length → (del[j]?.getD 0 = 0 ↔ EK[j]?.getD 0 ∉ RK.take i)) :
    ∀ j, j < EK.length → (del[j]?.getD 0 = 0 ↔ EK[j]?.getD 0 ∉ RK.take (i + 1)) := by
  intro j hj
  rw [take_succ_getD RK i hi]
  simp only [List.mem_append, List.mem_singleton, not_or]
  exact ⟨fun h => ⟨(hinv j hj).mp h, fun heq => hnf j hj heq h⟩, fun h => (hinv j hj).mpr h.1⟩

theorem unmatched_succ (RK EK : List Int) (j : Nat) (hj : j < EK.length) :
    unmatched RK (EK.take (j + 1)) =
      unmatched RK (EK.take j) ++ (if EK[j]?.getD 0 ∈ RK then [] else [EK[j]?.getD 0]) := by
  rw [take_succ_getD EK j hj, unmatched, List.filter_append]
  by_cases h : EK[j]?.getD 0 ∈ RK <;> simp [h, unmatched]

theorem unmatched_length_le (RK l : List Int) : (unmatched RK l).length ≤ l.length :=
  List.length_filter_le _ _

/-- Swapping two places of a list keeps every count. -/
theorem count_swap (l : List Int) (a b : Nat) (ha : a < l.length) (hb : b < l.length)
    (hab : a ≠ b) (k : Int) :
    ((l.set a (l[b]?.getD 0)).set b (l[a]?.getD 0)).count k = l.count k := by
  rw [LHL.Lib.getD_eq_getElem ha, LHL.Lib.getD_eq_getElem hb]
  have hx : l[a] = k → 1 ≤ l.count k := fun h => List.count_pos_iff.mpr (h ▸ List.getElem_mem ha)
  rw [List.count_set (by simpa using hb), List.count_set ha, List.getElem_set_ne hab]
  by_cases h1 : l[a] = k <;> by_cases h2 : l[b] = k <;>
    simp only [beq_iff_eq, h1, h2, ite_true, ite_false] <;> (try have := hx h1) <;> omega

theorem count_take_swap (l : List Int) (m a b : Nat) (ha : a < m) (hb : b < m)
    (hm : m ≤ l.length) (hab : a ≠ b) (k : Int) :
    (((l.set a (l[b]?.getD 0)).set b (l[a]?.getD 0)).take m).count k = (l.take m).count k := by
  rw [List.take_set, List.take_set]
  have e1 : l[b]?.getD 0 = (l.take m)[b]?.getD 0 := by rw [LHL.Lib.getD_take]; simp [hb]
  have e2 : l[a]?.getD 0 = (l.take m)[a]?.getD 0 := by rw [LHL.Lib.getD_take]; simp [ha]
  rw [e1, e2]
  exact count_swap (l.take m) a b (by simp; omega) (by simp; omega) hab k

/-- The counts the spec asks for, from those of the rule keys and the unmatched entry keys. -/
theorem final_counts (rk ek out : List Int) (hr : rk.Nodup) (he : ek.Nodup)
    (hc : ∀ k, out.count k = (rk ++ unmatched rk ek).count k) :
    (∀ k ∈ rk, out.count k = 1) ∧ (∀ k ∈ ek, k ∉ rk → out.count k = 1) ∧
      (∀ k ∈ out, k ∈ rk ∨ k ∈ ek) := by
  refine ⟨fun k hk => ?_, fun k hk hnr => ?_, fun k hk => ?_⟩
  · rw [hc, List.count_append, hr.count_of_mem hk, List.count_eq_zero_of_not_mem]
    simp [unmatched, hk]
  · rw [hc, List.count_append, List.count_eq_zero_of_not_mem hnr, unmatched,
      List.count_filter (by simpa using hnr), he.count_of_mem hk]
  · have h0 : 0 < out.count k := List.count_pos_iff.mpr hk
    rw [hc] at h0
    have hm := List.count_pos_iff.mp h0
    simp only [List.mem_append, unmatched, List.mem_filter, decide_eq_true_eq] at hm
    rcases hm with h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h

abbrev arg (i : InitialState) (j : Nat) : Int := i.2.getD j 0

/-! ### `find` -/

def findSpec : Contract :=
  .returning
    (fun i => 0 ≤ i.1.vars "ne" ∧ (i.1.arrs "ek").length = (i.1.vars "ne").toNat ∧
      (i.1.arrs "del").length = (i.1.vars "ne").toNat)
    fun i v γ' => γ' = i.1 ∧
      ((v = -1 ∧ ∀ j : Nat, j < (i.1.vars "ne").toNat →
          (i.1.arrs "ek")[j]?.getD 0 = arg i 0 → (i.1.arrs "del")[j]?.getD 0 ≠ 0) ∨
       (0 ≤ v ∧ v < i.1.vars "ne" ∧ (i.1.arrs "ek")[v.toNat]?.getD 0 = arg i 0 ∧
          (i.1.arrs "del")[v.toNat]?.getD 0 = 0))

/-- `find`'s loop: no live entry with the key below `j`, or `r` is one. -/
def findInv (γ : GlobalState) (key : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "key" = key ∧ 0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ γ.vars "ne" ∧
  ((τ.lv "r" = -1 ∧ ∀ j : Nat, j < (τ.lv "j").toNat →
      (γ.arrs "ek")[j]?.getD 0 = key → (γ.arrs "del")[j]?.getD 0 ≠ 0) ∨
   (0 ≤ τ.lv "r" ∧ τ.lv "r" < τ.lv "j" ∧ (γ.arrs "ek")[(τ.lv "r").toNat]?.getD 0 = key ∧
      (γ.arrs "del")[(τ.lv "r").toNat]?.getD 0 = 0))

/-! ### `sortKeys` -/

def sortSpec : Contract :=
  .void
    (fun i => 0 ≤ i.1.vars "m" ∧ (i.1.vars "m").toNat ≤ (i.1.arrs "out").length)
    fun i γ' => γ'.vars = i.1.vars ∧ ∀ k : Int,
      ((γ'.arrs "out").take (i.1.vars "m").toNat).count k =
        ((i.1.arrs "out").take (i.1.vars "m").toNat).count k

/-- What the sort keeps: the scalars, the length of `out`, the counts of its first `m`. -/
def Kept (γ : GlobalState) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ (τ.arr "out").length = (γ.arrs "out").length ∧
  ∀ k : Int, ((τ.arr "out").take (γ.vars "m").toNat).count k =
    ((γ.arrs "out").take (γ.vars "m").toNat).count k

def outerInv (γ : GlobalState) (τ : State) : Prop := Kept γ τ ∧ 1 ≤ τ.lv "p"

def innerInv (γ : GlobalState) (p : Int) (τ : State) : Prop :=
  Kept γ τ ∧ τ.lv "p" = p ∧ 1 ≤ p ∧ p < γ.vars "m" ∧ 0 ≤ τ.lv "q" ∧ τ.lv "q" ≤ p

def specs : List (PName × Contract) := [("find", findSpec), ("sortKeys", sortSpec)]

theorem body_find :
    ProcWp (specContracts prog.table specs) findSpec prog.table "find" := by
  refine ⟨find, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [key], _ =>
    obtain ⟨hne, hek, hdel⟩ := hpre
    dsimp only at hne hek hdel
    simp only [find, findSpec]
    wp_steps
    wp_while findInv γ key
    case init =>
      simp only [findInv]; wp_eval
      exact ⟨hne, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨γ', l⟩ ⟨hg', hkey, hj0, hjn, hr⟩ hg
      obtain rfl : γ = γ' := hg'.symm
      wp_eval at hg hkey hj0 hjn hr
      obtain ⟨hr1, hjlt⟩ := hg
      have hb : (l "j").toNat < (γ.arrs "ek").length := by omega
      have hbd : (l "j").toNat < (γ.arrs "del").length := by omega
      have hleft : ∀ j : Nat, j < (l "j").toNat →
          (γ.arrs "ek")[j]?.getD 0 = key → (γ.arrs "del")[j]?.getD 0 ≠ 0 := by
        rcases hr with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · omega
      wp_if hc
      case wpGuard => exact ⟨⟨hj0, hb⟩, fun _ => ⟨hj0, hbd⟩⟩
      case wpThen =>
        wp_steps
        simp only [LHL.WP.onOk_ok]
        refine ⟨rfl, ?_, ?_, ?_, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩ <;> (try wp_eval) <;>
          first | omega | exact hkey | exact hc.1.2.trans hkey | exact hc.2.2
      case wpElse =>
        wp_steps
        simp only [LHL.WP.onOk_ok]
        refine ⟨rfl, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩ <;> (try wp_eval) <;>
          first | omega | exact hkey | exact hr1 | skip
        intro j' hj' hk
        by_cases hlt : j' < (l "j").toNat
        · exact hleft j' hlt hk
        · obtain rfl : j' = (l "j").toNat := by omega
          rcases hc with ⟨_, hne⟩ | ⟨_, _, hd⟩
          · exact absurd (hk.trans hkey.symm) hne
          · exact hd
    case exit =>
      rintro ⟨γ', l⟩ ⟨hg', hkey, hj0, hjn, hr⟩ hg
      obtain rfl : γ = γ' := hg'.symm
      wp_eval at hg hkey hj0 hjn hr
      wp_steps
      simp only [Contract.returning, arg, List.getD_cons_zero]
      wp_eval
      rcases hr with ⟨hr1, hl⟩ | ⟨h0, hlt, h1, h2⟩
      · exact Or.inl ⟨hr1, fun j hj => hl j (by omega)⟩
      · exact Or.inr ⟨h0, by omega, h1, h2⟩

theorem body_sortKeys :
    ProcWp (specContracts prog.table specs) sortSpec prog.table "sortKeys" := by
  refine ⟨sortKeys, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  obtain ⟨hm0, hml⟩ := hpre
  dsimp only at hm0 hml
  simp only [sortKeys, sortSpec]
  wp_steps
  wp_while outerInv γ
  case init => simp only [outerInv, Kept]; wp_eval
  case guard => intro τ _; wp_eval
  case body =>
    rintro ⟨γ', l⟩ ⟨⟨hv, hlo, hc⟩, hp⟩ hg
    wp_eval at hv hlo hc hp hg
    rw [hv] at hg
    wp_steps
    wp_while innerInv γ (l "p")
    case init =>
      simp only [innerInv, Kept]; wp_eval
      exact ⟨⟨hv, hlo, hc⟩, hp, hg, by omega⟩
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨γ'', l'⟩ ⟨⟨hv', hlo', hc'⟩, hpp, hp1, hpm, hq0, hqp⟩ hg'
      wp_eval at hv' hlo' hc' hpp hq0 hqp
      wp_if hq
      case wpThen =>
        have hb1 : (l' "q" - 1).toNat < (γ''.arrs "out").length := by omega
        have hb2 : (l' "q").toNat < (γ''.arrs "out").length := by omega
        wp_step [hb1]
        wp_step [hb2]
        wp_if hxy
        case wpThen =>
          wp_step [hb1]
          wp_step [hb2]
          wp_steps
          simp only [LHL.WP.onOk_ok, innerInv, Kept]
          refine ⟨⟨?_, ?_, ?_⟩, ?_, hp1, hpm, ?_, ?_⟩ <;> (try wp_eval) <;>
            first | exact hv' | omega | (simp only [List.length_set]; exact hlo') | skip
          intro k
          rw [count_take_swap (γ''.arrs "out") (γ.vars "m").toNat (l' "q" - 1).toNat
            (l' "q").toNat (by omega) (by omega) (by omega) (by omega)]
          exact hc' k
        case wpElse =>
          wp_steps
          simp only [LHL.WP.onOk_ok, innerInv, Kept]
          refine ⟨⟨?_, ?_, ?_⟩, ?_, hp1, hpm, ?_, ?_⟩ <;> (try wp_eval) <;>
            first | exact hv' | exact hlo' | exact hc' | omega
      case wpElse =>
        wp_steps
        simp only [LHL.WP.onOk_ok, innerInv, Kept]
        refine ⟨⟨?_, ?_, ?_⟩, ?_, hp1, hpm, ?_, ?_⟩ <;> (try wp_eval) <;>
          first | exact hv' | exact hlo' | exact hc' | omega
    case exit =>
      rintro ⟨γ'', l'⟩ ⟨⟨hv', hlo', hc'⟩, hpp, hp1, hpm, hq0, hqp⟩ hg'
      wp_eval at hv' hlo' hc' hpp hq0 hqp
      wp_steps
      simp only [LHL.WP.onOk_ok, outerInv, Kept]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> (try wp_eval) <;>
        first | exact hv' | exact hlo' | exact hc' | omega
  case exit =>
    rintro ⟨γ', l⟩ ⟨⟨hv, hlo, hc⟩, hp⟩ hg
    wp_eval at hv hlo hc hp
    simp only [Contract.void]
    exact ⟨hv, hc⟩

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_find
  · split at hs
    · cases hs; subst_vars; exact body_sortKeys
    · cases hs

/-! ## The theorem -/

/-- What both loops of `main` keep: the sizes, the key arrays, the lengths. -/
def Frame (gv : GVar → Int) (ct : GAVar → List Int) (τ : State) : Prop :=
  τ.gv "nr" = gv "nr" ∧ τ.gv "ne" = gv "ne" ∧ τ.arr "rk" = ct "rk" ∧ τ.arr "ek" = ct "ek" ∧
  (τ.arr "del").length = (ct "ek").length ∧
  (τ.arr "out").length = (ct "rk").length + (ct "ek").length

/-- The rule loop: the first `i` rule keys pushed, and an entry deleted iff a rule
    among them has its key. -/
def inv1 (gv : GVar → Int) (ct : GAVar → List Int) (τ : State) : Prop :=
  Frame gv ct τ ∧ 0 ≤ τ.lv "i" ∧ τ.lv "i" ≤ gv "nr" ∧ τ.gv "m" = τ.lv "i" ∧
  (τ.arr "out").take (τ.lv "i").toNat = (ct "rk").take (τ.lv "i").toNat ∧
  ∀ j : Nat, j < (ct "ek").length →
    ((τ.arr "del")[j]?.getD 0 = 0 ↔ (ct "ek")[j]?.getD 0 ∉ (ct "rk").take (τ.lv "i").toNat)

/-- The second loop: every rule key, then the unmatched keys of the first `j` entries. -/
def inv2 (gv : GVar → Int) (ct : GAVar → List Int) (τ : State) : Prop :=
  Frame gv ct τ ∧ 0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ gv "ne" ∧
  τ.gv "m" = (((ct "rk").length +
    (unmatched (ct "rk") ((ct "ek").take (τ.lv "j").toNat)).length : Nat) : Int) ∧
  (τ.arr "out").take (τ.gv "m").toNat =
    ct "rk" ++ unmatched (ct "rk") ((ct "ek").take (τ.lv "j").toNat) ∧
  ∀ j : Nat, j < (ct "ek").length →
    ((τ.arr "del")[j]?.getD 0 = 0 ↔ (ct "ek")[j]?.getD 0 ∉ ct "rk")

set_option maxHeartbeats 800000 in
theorem assess_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, ct, rfl, hlen⟩ := hentry
  have hrk := hlen "rk"
  have hek := hlen "ek"
  have hdl := hlen "del"
  have hol := hlen "out"
  simp [prog, findSize, evalExpr, IntBinOp.apply] at hrk hek hdl hol
  simp only [spec] at hpre
  wp_eval at hpre
  obtain ⟨hnr, hne, hrnd, hend, hdel0⟩ := hpre
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hnr
  obtain ⟨E, hE⟩ := Int.eq_ofNat_of_zero_le hne
  rw [hN, Int.toNat_natCast] at hrk
  rw [hE, Int.toNat_natCast] at hek hdl
  rw [hN, hE, ← Int.natCast_add, Int.toNat_natCast] at hol
  clear hlen
  simp only [main]
  wp_steps
  wp_while inv1 gv ct
  case init =>
    simp only [inv1, Frame]; wp_eval
    refine ⟨⟨by omega, by omega⟩, hnr, by simp, fun j hj => ?_⟩
    simp only [List.take_zero, List.not_mem_nil, not_false_eq_true, iff_true]
    exact hdel0 _ (LHL.Lib.getD_mem (by omega))
  case guard => intro τ _; wp_eval
  case body =>
    rintro ⟨γ, l⟩ ⟨⟨hfnr, hfne, hfrk, hfek, hfdl, hfol⟩, hi0, hinr, hm, htake, hdinv⟩ hg
    wp_eval at hg hfnr hfne hfrk hfek hfdl hfol hi0 hinr hm htake hdinv
    have ci : ((l "i").toNat : Int) = l "i" := Int.toNat_of_nonneg hi0
    have hi : (l "i").toNat < (ct "rk").length := by omega
    have hiR : (l "i").toNat < (γ.arrs "rk").length := by rw [hfrk]; exact hi
    have hm0 : 0 ≤ γ.vars "m" := by omega
    have hmb : (γ.vars "m").toNat < (γ.arrs "out").length := by omega
    have hsucc : (l "i" + 1).toNat = (l "i").toNat + 1 := by omega
    wp_call
    case pre =>
      refine ⟨by omega, ?_, ?_⟩ <;> simp only [hfne, hfek, hfdl, hek, hE, Int.toNat_natCast]
    case post =>
      intro f γ₁ ⟨hγ₁, hf⟩
      obtain rfl : γ = γ₁ := hγ₁.symm
      simp only [arg, List.getD_cons_zero, hfek, hfrk, hfne, hE, Int.toNat_natCast] at hf
      wp_if hf0
      case wpThen =>
        rcases hf with ⟨hfm, _⟩ | ⟨hfp, hfn, hfk, hfd⟩
        · exact absurd hf0 (by omega)
        have cf : ((f.toNat : Nat) : Int) = f := Int.toNat_of_nonneg hfp
        have hfb : f.toNat < (γ.arrs "del").length := by omega
        have hD := del_found (ct "rk") (ct "ek") (γ.arrs "del") hend (l "i").toNat f.toNat hi
          (by omega) hfk hdinv hfb
        wp_step [hfb]
        wp_step [hmb, hiR]
        wp_steps
        simp only [LHL.WP.onOk_ok, inv1, Frame]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> (try wp_eval) <;>
          first | exact hfnr | exact hfne | exact hfrk | exact hfek | omega | (simp only [List.length_set]; omega) | skip
        · rw [hm, hsucc, take_set_succ _ _ _ (by omega), htake, take_succ_getD _ _ hi, hfrk]
        · intro j hj
          have h := hD j hj
          rw [← hsucc] at h
          wp_eval at h
          exact h
      case wpElse =>
        rcases hf with ⟨hfm, hnf⟩ | ⟨hfp, _⟩
        · have hD := del_notfound (ct "rk") (ct "ek") (γ.arrs "del") (l "i").toNat hi
            (fun j hj => hnf j (by omega)) hdinv
          wp_steps
          wp_step [hmb, hiR]
          wp_steps
          simp only [LHL.WP.onOk_ok, inv1, Frame]
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> (try wp_eval) <;>
            first | exact hfnr | exact hfne | exact hfrk | exact hfek | omega | (simp only [List.length_set]; omega) | skip
          · rw [hm, hsucc, take_set_succ _ _ _ (by omega), htake, take_succ_getD _ _ hi, hfrk]
          · intro j hj
            have h := hD j hj
            rw [← hsucc] at h
            try wp_eval at h
            exact h
        · exact absurd hfp (by omega)
  case exit =>
    rintro ⟨γ, l⟩ ⟨⟨hfnr, hfne, hfrk, hfek, hfdl, hfol⟩, hi0, hinr, hm, htake, hdinv⟩ hg
    wp_eval at hg hfnr hfne hfrk hfek hfdl hfol hi0 hinr hm htake hdinv
    have ci : ((l "i").toNat : Int) = l "i" := Int.toNat_of_nonneg hi0
    have hfull : (ct "rk").take (l "i").toNat = ct "rk" := List.take_of_length_le (by omega)
    rw [hfull] at htake hdinv
    wp_steps
    wp_while inv2 gv ct
    case init =>
      simp only [inv2, Frame]; wp_eval
      have hmi : (γ.vars "m").toNat = (l "i").toNat := by rw [hm]
      and_intros <;> first | exact hfrk | exact hfek | exact hfdl | exact hfol | exact hdinv | exact hne | omega | skip
      · simp only [List.take_zero, unmatched, List.filter_nil, List.length_nil, Nat.add_zero]; omega
      · simp only [List.take_zero, unmatched, List.filter_nil, List.append_nil]
        rw [hmi]; exact htake
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨γ, l⟩ ⟨⟨hfnr, hfne, hfrk, hfek, hfdl, hfol⟩, hj0, hjne, hm, htake, hdinv⟩ hg
      wp_eval at hg hfnr hfne hfrk hfek hfdl hfol hj0 hjne hm htake hdinv
      have cj : ((l "j").toNat : Int) = l "j" := Int.toNat_of_nonneg hj0
      have hj : (l "j").toNat < (ct "ek").length := by omega
      have hjE : (l "j").toNat < (γ.arrs "ek").length := by rw [hfek]; exact hj
      have hjD : (l "j").toNat < (γ.arrs "del").length := by omega
      have hu : (unmatched (ct "rk") ((ct "ek").take (l "j").toNat)).length ≤ (l "j").toNat :=
        Nat.le_trans (unmatched_length_le _ _) (List.length_take_le _ _)
      have hmt : (γ.vars "m").toNat =
          (ct "rk").length + (unmatched (ct "rk") ((ct "ek").take (l "j").toNat)).length := by
        rw [hm, Int.toNat_natCast]
      have hmb : (γ.vars "m").toNat < (γ.arrs "out").length := by omega
      have hm0 : 0 ≤ γ.vars "m" := by omega
      have hsucc : (l "j" + 1).toNat = (l "j").toNat + 1 := by omega
      wp_if hd
      case wpGuard => exact ⟨hj0, hjD⟩
      case wpThen =>
        have hnot : (ct "ek")[(l "j").toNat]?.getD 0 ∉ ct "rk" := (hdinv _ hj).mp hd.2
        have hst : 0 ≤ γ.vars "m" ∧ (γ.vars "m").toNat < (γ.arrs "out").length := ⟨hm0, hmb⟩
        have hrd : 0 ≤ l "j" ∧ (l "j").toNat < (γ.arrs "ek").length := ⟨hj0, hjE⟩
        wp_steps [hst, hrd]
        simp only [LHL.WP.onOk_ok, inv2, Frame]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> (try wp_eval) <;>
          first | exact hfnr | exact hfne | exact hfrk | exact hfek | exact hdinv | omega | (simp only [List.length_set]; omega) | skip
        · rw [hsucc, unmatched_succ _ _ _ hj, if_neg hnot]; simp; omega
        · rw [show (γ.vars "m" + 1).toNat = (γ.vars "m").toNat + 1 by omega,
            take_set_succ _ _ _ hmb, htake, hsucc, unmatched_succ _ _ _ hj, if_neg hnot,
            List.append_assoc, hfek]
      case wpElse =>
        have hin : (ct "ek")[(l "j").toNat]?.getD 0 ∈ ct "rk" := by
          apply Classical.byContradiction; intro hc
          have h1 := (hdinv _ hj).mpr hc
          first | exact hd ⟨⟨hj0, hjD⟩, h1⟩ | exact hd ⟨hj0, hjD, h1⟩ | exact hd h1 | (simp_all; done)
        wp_steps
        simp only [LHL.WP.onOk_ok, inv2, Frame]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> (try wp_eval) <;>
          first | exact hfnr | exact hfne | exact hfrk | exact hfek | exact hfdl | exact hfol | exact hdinv | omega | skip
        · rw [hsucc, unmatched_succ _ _ _ hj]; simp only [hin, ↓reduceIte, List.append_nil]; exact hm
        · rw [hsucc, unmatched_succ _ _ _ hj]; simp only [hin, ↓reduceIte, List.append_nil]; exact htake
    case exit =>
      rintro ⟨γ, l⟩ ⟨⟨hfnr, hfne, hfrk, hfek, hfdl, hfol⟩, hj0, hjne, hm, htake, hdinv⟩ hg
      wp_eval at hg hfnr hfne hfrk hfek hfdl hfol hj0 hjne hm htake hdinv
      have cj : ((l "j").toNat : Int) = l "j" := Int.toNat_of_nonneg hj0
      have hfullE : (ct "ek").take (l "j").toNat = ct "ek" := List.take_of_length_le (by omega)
      rw [hfullE] at hm htake
      have hu : (unmatched (ct "rk") (ct "ek")).length ≤ (ct "ek").length :=
        unmatched_length_le _ _
      have hmt : (γ.vars "m").toNat = (ct "rk").length + (unmatched (ct "rk") (ct "ek")).length := by
        rw [hm, Int.toNat_natCast]
      wp_call
      case pre => exact ⟨by omega, by omega⟩
      case post =>
        intro γ' ⟨hv, hc⟩
        try dsimp only at hv hc
        simp only [spec]
        wp_eval
        rw [hv]
        exact final_counts _ _ _ hrnd hend fun k => by rw [hc k, htake]

end Leadline.Assess
