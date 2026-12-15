/-
Rule "No two rules read from the feature files share a symbol and rule id" (pattern `bounds`)
for `readRules` in `packages/core/src/gherkin.ts`: the rules it returns have pairwise different
pairs of symbol and rule id, whatever `readRule` gives for each parsed rule.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.ReadRules

open LHL LHL.WP LHL.Interp

/-! ## Encoding

`readRules` walks the parsed rules of each feature, feature by feature, and calls `readRule`
on each. The two nested loops visit the parsed rules in one sequence, so the encoding numbers
them `0 .. np` in that order and walks them in one loop.

`readRule` is not encoded: for parsed rule `i` it may give back anything. `has[i]` is not 0
when it returns a rule, whose symbol is `sym[i]`, rule id `rid[i]` and key (`ruleKey`) `key[i]`,
each a string named by an id. The problems it returns are not encoded.

The `Map` `seen`, from keys to locations, is the list `seen[0..s)` of its keys in the order
they were set. `seen.get(key)` is `undefined` exactly when the key is not among them (a location
is an object, never `undefined`); the inner loop looks for it from the start (`found`), and
`seen.set` of a new key appends it. `rules.push(read.rule)` appends `i` to `out[0..n)`, and
each `duplicate-rule` problem adds 1 to `ndup`. The harness `main` stores `rules.length` in
`nout`. -/

def main : Proc where
  params := []
  locals := ["i", "n", "s", "k", "found", "j"]
  body :=
    "n" ::= 0 ;; "s" ::= 0 ;; "i" ::= 0 ;;
    WHILE (V "i" <? G "np")
      (WHEN (A "has" (V "i") !=? 0)
        ("k" ::= A "key" (V "i") ;; "found" ::= 0 ;; "j" ::= 0 ;;
          WHILE (V "j" <? V "s")
            (WHEN (A "seen" (V "j") ==? V "k") ("found" ::= 1) ;; "j" ::= V "j" + 1) ;;
          IF (V "found" ==? 0)
            (A "seen" (V "s") ::= V "k" ;; "s" ::= V "s" + 1 ;;
              A "out" (V "n") ::= V "i" ;; "n" ::= V "n" + 1)
            (G "ndup" ::= G "ndup" + 1)) ;;
        "i" ::= V "i" + 1) ;;
    G "nout" ::= V "n"

def prog : Program where
  ints := ["np", "nout", "ndup"]
  arrays := [("has", G "np"), ("sym", G "np"), ("rid", G "np"), ("key", G "np"),
    ("seen", G "np"), ("out", G "np")]
  procs := [("main", main)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "No two rules read from the feature files share a symbol and rule id" (`bounds`).
`Assumes: the feature files are any parsed Gherkin documents`.

`pre`: `np ≥ 0`, and the key is a function of the symbol and the rule id: two parsed rules
that `readRule` reads with the same symbol and the same rule id have the same key
(`ruleKey` is `` `${symbol}#${ruleId}` ``). Nothing else: `readRule` may return any rule, or
none, for each parsed rule, and two different keys may even share an id.

`post`: each rule returned is one that `readRule` read (`out[t]` is a parsed rule `< np` with
`has` not 0), and no two rules returned have the same symbol and the same rule id. -/

/-- Entry `k` of `l`; 0 past its end. -/
def ix (l : List Int) (k : Nat) : Int := l[k]?.getD 0

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "np" ∧
    ∀ a, a < (σ.gv "np").toNat → ∀ b, b < (σ.gv "np").toNat →
      ix (σ.arr "has") a ≠ 0 ∧ ix (σ.arr "has") b ≠ 0 ∧
        ix (σ.arr "sym") a = ix (σ.arr "sym") b ∧ ix (σ.arr "rid") a = ix (σ.arr "rid") b →
      ix (σ.arr "key") a = ix (σ.arr "key") b
  post := fun σ e =>
    (∀ t, t < (e.state.gv "nout").toNat →
      0 ≤ ix (e.state.arr "out") t ∧ ix (e.state.arr "out") t < σ.gv "np" ∧
        ix (σ.arr "has") (ix (e.state.arr "out") t).toNat ≠ 0) ∧
    ∀ b, b < (e.state.gv "nout").toNat → ∀ a, a < b →
      ¬ (ix (σ.arr "sym") (ix (e.state.arr "out") a).toNat =
            ix (σ.arr "sym") (ix (e.state.arr "out") b).toNat ∧
          ix (σ.arr "rid") (ix (e.state.arr "out") a).toNat =
            ix (σ.arr "rid") (ix (e.state.arr "out") b).toNat)

/-! ## Checks against the tests

The rule's scenario: two feature files hold the same rule, so `readRule` reads it twice with
the same symbol (1), rule id (2) and key (3); one rule comes back and one `duplicate-rule` is
reported. The unit test: the same rule twice in one feature keeps the first. Also: a parsed
rule `readRule` skips is skipped; different rule ids are both kept; three copies keep one and
report two; no parsed rule gives none; equal keys drop the second rule even when the symbols
differ. `post` accepts the scenario's result and rejects keeping both copies or a skipped
rule; `pre` rejects equal symbols and rule ids with different keys. -/

def input (has sym rid key : List Int) : State :=
  mkEntry prog (vals [("np", has.length)])
    (arrs [("has", has), ("sym", sym), ("rid", rid), ("key", key)])

/-- `out[0..nout)` and `ndup` after running `main`, or `none` on a fault. -/
def result (has sym rid key : List Int) : Option (List Int × Int) :=
  match runMain prog 10000 (input has sym rid key) [] with
  | .done (.ok e, _) => some ((e.state.arr "out").take (e.state.gv "nout").toNat, e.state.gv "ndup")
  | _ => none

example : result [1, 1] [1, 1] [2, 2] [3, 3] = some ([0], 1) := by decide
example : result [0, 1] [0, 1] [0, 2] [0, 3] = some ([1], 0) := by decide
example : result [1, 1] [1, 1] [2, 4] [3, 5] = some ([0, 1], 0) := by decide
example : result [1, 0, 1, 1] [1, 0, 1, 1] [2, 0, 2, 2] [3, 0, 3, 3] = some ([0], 2) := by decide
example : result [] [] [] [] = some ([], 0) := by decide
example : result [1, 1] [1, 4] [2, 5] [3, 3] = some ([0], 1) := by decide
example : result [1, 1, 1] [1, 1, 6] [2, 4, 2] [3, 5, 7] = some ([0, 1, 2], 0) := by decide

def final (has sym rid key out : List Int) (n : Int) : State :=
  ((input has sym rid key).updGVar "nout" n).updArr "out" out

example : spec.pre (input [1, 1] [1, 1] [2, 2] [3, 3]) := by simp only [spec]; decide
example : ¬ spec.pre (input [1, 1] [1, 1] [2, 2] [3, 4]) := by simp only [spec]; decide
example : spec.post (input [1, 1] [1, 1] [2, 2] [3, 3])
    (.ok (final [1, 1] [1, 1] [2, 2] [3, 3] [0, 0] 1)) := by simp only [spec]; decide
example : ¬ spec.post (input [1, 1] [1, 1] [2, 2] [3, 3])
    (.ok (final [1, 1] [1, 1] [2, 2] [3, 3] [0, 1] 2)) := by simp only [spec]; decide
example : ¬ spec.post (input [0, 1] [0, 1] [0, 2] [0, 3])
    (.ok (final [0, 1] [0, 1] [0, 2] [0, 3] [0, 0] 1)) := by simp only [spec]; decide

/-! ## Proof -/

theorem gs (l : List Int) (i k : Nat) (v : Int) (hi : i < l.length) :
    (l.set i v)[k]?.getD 0 = if i = k then v else l[k]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : i = k
  · subst h; simp [hi]
  · simp [h]

theorem ix_set (l : List Int) (i k : Nat) (v : Int) (hi : i < l.length) :
    ix (l.set i v) k = if i = k then v else ix l k := gs l i k v hi

/-- After `n` rules kept from the first `i` parsed rules: `out[t]` is a parsed rule read,
`seen[t]` its key, and the keys `seen[0..n)` are pairwise different. -/
structure Kept (H K : List Int) (i n : Nat) (S O : List Int) : Prop where
  out_ok : ∀ t, t < n →
    0 ≤ ix O t ∧ ix O t < i ∧ ix H (ix O t).toNat ≠ 0 ∧ ix S t = ix K (ix O t).toNat
  distinct : ∀ b, b < n → ∀ a, a < b → ix S a ≠ ix S b

theorem kept_zero {H K S O : List Int} {i : Nat} : Kept H K i 0 S O :=
  ⟨fun t ht => absurd ht (Nat.not_lt_zero t), fun b hb => absurd hb (Nat.not_lt_zero b)⟩

theorem kept_mono {H K S O : List Int} {i n i' n' : Nat} (h : Kept H K i n S O)
    (hi : i ≤ i') (hn : n' = n) : Kept H K i' n' S O := by
  subst hn
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun t ht => ?_, h2⟩
  obtain ⟨a1, a2, a3, a4⟩ := h1 t ht
  exact ⟨a1, by omega, a3, a4⟩

theorem kept_push {H K S O : List Int} {i n i' n' ps po : Nat} {vk vi : Int}
    (h : Kept H K i n S O) (hS : n < S.length) (hO : n < O.length)
    (hps : ps = n) (hpo : po = n) (hvi : vi = i) (hvk : vk = ix K i) (hH : ix H i ≠ 0)
    (hnew : ∀ t, t < n → ix S t ≠ vk) (hi' : i' = i + 1) (hn' : n' = n + 1) :
    Kept H K i' n' (S.set ps vk) (O.set po vi) := by
  subst ps po i' n' vi vk
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun t ht => ?_, fun b hb a hab => ?_⟩
  · by_cases e : n = t
    · subst e
      rw [ix_set _ _ _ _ hS, ix_set _ _ _ _ hO, if_pos rfl, if_pos rfl, Int.toNat_natCast]
      exact ⟨Int.natCast_nonneg _, by omega, hH, rfl⟩
    · rw [ix_set _ _ _ _ hS, ix_set _ _ _ _ hO, if_neg e, if_neg e]
      obtain ⟨a1, a2, a3, a4⟩ := h1 t (by omega)
      exact ⟨a1, by omega, a3, a4⟩
  · rw [ix_set _ _ _ _ hS, ix_set _ _ _ _ hS, if_neg (show ¬ n = a by omega)]
    by_cases e : n = b
    · rw [if_pos e]; exact hnew a (by omega)
    · rw [if_neg e]; exact h2 b (by omega) a hab

theorem notin_succ {S : List Int} {k : Int} {j : Nat} (h : ∀ t, t < j → ix S t ≠ k)
    (hj : ix S j ≠ k) : ∀ t, t < j + 1 → ix S t ≠ k := by
  intro t ht
  rcases Nat.lt_or_ge t j with h1 | h1
  · exact h t h1
  · rw [show t = j by omega]; exact hj

/-- Outer loop: the first `i` parsed rules are done. -/
def OI (H K : List Int) (N : Nat) (τ : State) : Prop :=
  τ.glob.vars "np" = N ∧ τ.glob.arrs "has" = H ∧ τ.glob.arrs "key" = K ∧
    (τ.glob.arrs "seen").length = N ∧ (τ.glob.arrs "out").length = N ∧
    0 ≤ τ.loc "n" ∧ τ.loc "n" ≤ τ.loc "i" ∧ τ.loc "i" ≤ N ∧ τ.loc "s" = τ.loc "n" ∧
    Kept H K (τ.loc "i").toNat (τ.loc "n").toNat (τ.glob.arrs "seen") (τ.glob.arrs "out")

/-- Inner loop: `found` is 0 only if `seen[0..j)` does not hold `k`. -/
def II (γ : GlobalState) (i n k : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.loc "i" = i ∧ τ.loc "n" = n ∧ τ.loc "s" = n ∧ τ.loc "k" = k ∧
    0 ≤ τ.loc "j" ∧ τ.loc "j" ≤ n ∧
    (τ.loc "found" = 0 → ∀ t, t < (τ.loc "j").toNat → ix (γ.arrs "seen") t ≠ k)

/-- One turn of the outer loop keeps `OI`. -/
theorem outer_body {H K : List Int} {N : Nat} {γ : GlobalState} {l : Var → Int}
    {Q : Exit → Prop}
    (hnp : γ.vars "np" = N) (hh : γ.arrs "has" = H) (hk : γ.arrs "key" = K)
    (hsl : (γ.arrs "seen").length = N) (hol : (γ.arrs "out").length = N)
    (hn0 : 0 ≤ l "n") (hni : l "n" ≤ l "i") (hiN : l "i" < N) (hs : l "s" = l "n")
    (hkept : Kept H K (l "i").toNat (l "n").toNat (γ.arrs "seen") (γ.arrs "out"))
    (hhl : H.length = N) (hkl : K.length = N) :
    WpD prog.table (specContracts prog.table [])
      (WHEN (A "has" (V "i") !=? 0)
        ("k" ::= A "key" (V "i") ;; "found" ::= 0 ;; "j" ::= 0 ;;
          WHILE (V "j" <? V "s")
            (WHEN (A "seen" (V "j") ==? V "k") ("found" ::= 1) ;; "j" ::= V "j" + 1) ;;
          IF (V "found" ==? 0)
            (A "seen" (V "s") ::= V "k" ;; "s" ::= V "s" + 1 ;;
              A "out" (V "n") ::= V "i" ;; "n" ::= V "n" + 1)
            (G "ndup" ::= G "ndup" + 1)) ;;
        "i" ::= V "i" + 1)
      (onOk (OI H K N) Q) { glob := γ, loc := l } := by
  have hi0 : 0 ≤ l "i" := by omega
  have hbh : (l "i").toNat < (γ.arrs "has").length := by rw [hh]; omega
  have hbk : (l "i").toNat < (γ.arrs "key").length := by rw [hk]; omega
  refine WpD.ite_seq_cases (fun ht => ?_) (fun hf => ?_) (by wp_eval [hi0, hbh])
  · wp_eval [hi0, hbh] at ht
    have hH : ix H (l "i").toNat ≠ 0 := by rw [← hh]; exact ht
    wp_steps [hi0, hbk]
    wp_while II γ (l "i") (l "n") ((γ.arrs "key")[(l "i").toNat]?.getD 0)
    case init =>
      unfold II
      wp_eval
      (try and_intros)
      all_goals first | rfl | omega | assumption | (intro t ht; omega) | (intro _ t ht; omega)
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨γ', l'⟩ ⟨hγ, hi', hn', hs', hk', hj0, hjn, hf⟩ hg'
      obtain rfl : γ = γ' := hγ.symm
      dsimp only at hi' hn' hs' hk' hj0 hjn hf
      wp_eval at hg'
      have hbs : (l' "j").toNat < (γ.arrs "seen").length := by omega
      refine WpD.ite_seq_cases (fun ht' => ?_) (fun hf' => ?_) (by wp_eval [hj0, hbs])
      · wp_steps
        unfold II
        wp_eval
        (try and_intros)
        all_goals first | rfl | omega | assumption
      · wp_eval [hj0, hbs] at hf'
        have hne : ix (γ.arrs "seen") (l' "j").toNat ≠ (γ.arrs "key")[(l "i").toNat]?.getD 0 := by
          rw [← hk']; exact hf'
        wp_steps
        unfold II
        wp_eval
        (try and_intros)
        all_goals first | rfl | omega | assumption |
          exact fun hz t ht => notin_succ (hf hz) hne t (by omega)
    case exit =>
      rintro ⟨γ', l'⟩ ⟨hγ, hi', hn', hs', hk', hj0, hjn, hf⟩ hg'
      obtain rfl : γ = γ' := hγ.symm
      dsimp only at hi' hn' hs' hk' hj0 hjn hf
      wp_eval at hg'
      have hS : (l "n").toNat < (γ.arrs "seen").length := by omega
      have hO : (l "n").toNat < (γ.arrs "out").length := by omega
      wp_if hf0
      · have hs0 : 0 ≤ l' "s" := by omega
        have hsb : (l' "s").toNat < (γ.arrs "seen").length := by omega
        have hn0' : 0 ≤ l' "n" := by omega
        have hnb : (l' "n").toNat < (γ.arrs "out").length := by omega
        wp_steps [hs0, hsb, hn0', hnb]
        unfold onOk OI
        wp_eval
        (try and_intros)
        all_goals first | rfl | omega | assumption | (simp only [List.length_set]; omega) |
          exact kept_push hkept hS hO (by omega) (by omega) (by omega)
            (by rw [hk', ← hk]; rfl) hH (fun t ht => by rw [hk']; exact hf hf0 t (by omega))
            (by omega) (by omega) | skip
      · wp_steps
        unfold onOk OI
        wp_eval
        (try and_intros)
        all_goals first | rfl | omega | assumption | exact kept_mono hkept (by omega) (by omega) | skip
  · wp_steps
    unfold onOk OI
    wp_eval
    (try and_intros)
    all_goals first | rfl | omega | assumption | exact kept_mono hkept (by omega) (by omega) | skip

/-- What `main` leaves: `nout` rules kept, with pairwise different keys. -/
def Final (H K : List Int) (N : Nat) (e : Exit) : Prop :=
  0 ≤ e.state.glob.vars "nout" ∧ e.state.glob.vars "nout" ≤ N ∧
    Kept H K N (e.state.glob.vars "nout").toNat (e.state.glob.arrs "seen")
      (e.state.glob.arrs "out")

theorem main_wp {γ0 : GlobalState} {N : Nat} (hnp : γ0.vars "np" = N)
    (hsl : (γ0.arrs "seen").length = N) (hol : (γ0.arrs "out").length = N)
    (hhl : (γ0.arrs "has").length = N) (hkl : (γ0.arrs "key").length = N) {l : Var → Int} :
    WpD prog.table (specContracts prog.table []) main.body
      (Final (γ0.arrs "has") (γ0.arrs "key") N) { glob := γ0, loc := l } := by
  simp only [main]
  wp_steps
  wp_while OI (γ0.arrs "has") (γ0.arrs "key") N
  case init =>
    unfold OI
    wp_eval
    (try and_intros)
    all_goals first | rfl | omega | assumption | exact kept_zero | skip
  case guard => intro τ _; wp_eval
  case body =>
    rintro ⟨γ, l'⟩ ⟨hnp', hh, hk, hsl', hol', hn0, hni, hiN, hs, hkept⟩ hg
    dsimp only at hnp' hh hk hsl' hol' hn0 hni hiN hs hkept
    wp_eval at hg
    exact outer_body hnp' hh hk hsl' hol' hn0 hni (by omega) hs hkept hhl hkl
  case exit =>
    rintro ⟨γ, l'⟩ ⟨hnp', hh, hk, hsl', hol', hn0, hni, hiN, hs, hkept⟩ hg
    dsimp only at hnp' hh hk hsl' hol' hn0 hni hiN hs hkept
    wp_eval at hg
    wp_steps
    simp only [Final, Exit.state]
    wp_eval
    (try and_intros)
    all_goals first | rfl | omega | assumption | exact kept_mono hkept (by omega) (by omega) | skip

theorem post_of_final {H K Sy Ri S O : List Int} {N : Nat} {m : Int}
    (hcons : ∀ a, a < N → ∀ b, b < N →
      ix H a ≠ 0 ∧ ix H b ≠ 0 ∧ ix Sy a = ix Sy b ∧ ix Ri a = ix Ri b → ix K a = ix K b)
    (hk : Kept H K N m.toNat S O) :
    (∀ t, t < m.toNat → 0 ≤ ix O t ∧ ix O t < N ∧ ix H (ix O t).toNat ≠ 0) ∧
    ∀ b, b < m.toNat → ∀ a, a < b →
      ¬ (ix Sy (ix O a).toNat = ix Sy (ix O b).toNat ∧ ix Ri (ix O a).toNat = ix Ri (ix O b).toNat) := by
  obtain ⟨h1, h2⟩ := hk
  refine ⟨fun t ht => ?_, fun b hb a hab hsr => ?_⟩
  · obtain ⟨a1, a2, a3, -⟩ := h1 t ht
    exact ⟨a1, a2, a3⟩
  · obtain ⟨a0, aN, aH, aS⟩ := h1 a (by omega)
    obtain ⟨b0, bN, bH, bS⟩ := h1 b hb
    have := hcons _ (by omega) _ (by omega) ⟨aH, bH, hsr.1, hsr.2⟩
    exact h2 b hb a hab (by rw [aS, bS, this])

/-! ## The theorem -/

theorem readRules_ok : Holds spec prog := by
  refine holds_of_specs (specs := []) (fun p s hs => by simp [specOf] at hs)
    ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have lhas := hlen "has"
  have lkey := hlen "key"
  have lseen := hlen "seen"
  have lout := hlen "out"
  simp [prog, findSize, evalExpr] at lhas lkey lseen lout
  simp only [spec, State.gv, State.arr] at hpre
  obtain ⟨hnp, hcons⟩ := hpre
  obtain ⟨N, hN⟩ : ∃ N : Nat, gv "np" = N := ⟨(gv "np").toNat, by omega⟩
  simp only [hN, Int.toNat_natCast] at hcons lhas lkey lseen lout
  refine WpD.conseq (main_wp (γ0 := ⟨gv, contents⟩) (l := fun _ => 0) hN lseen lout lhas lkey)
    fun e he => ?_
  obtain ⟨-, -, hk⟩ := he
  simp only [spec, State.gv, State.arr]
  rw [hN]
  exact post_of_final hcons hk

end Leadline.ReadRules
