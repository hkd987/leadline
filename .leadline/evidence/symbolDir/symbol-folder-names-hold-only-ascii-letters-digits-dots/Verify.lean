/-
Leadline dogfood run: `symbolDir` in `packages/core/src/paths.ts` (copied
unchanged as `paths.ts`), against the rule "Symbol folder names hold only ASCII
letters, digits, dots, underscores and hyphens" (pattern: bounds).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.SymbolDir

open LHL LHL.WP LHL.Interp

/-! ## Encoding

A string is a global array of its UTF-16 code units, with its length.

`symbol.replace(/[^A-Za-z0-9._-]/gu, '_')` replaces each code point outside
the class by one `_` (95).  With the `u` flag a code point is a surrogate pair
(a high surrogate `0xD800..0xDBFF` followed by a low one `0xDC00..0xDFFF`) or
any other single code unit, lone surrogates included.  The loop reads the code
unit `c = t[i]`: a unit in the class is copied and `i` moves by one; any other
unit writes 95, and `i` moves by two when `c` is a high surrogate followed by a
low one, by one otherwise.  The class holds only single units, so a pair is
never kept.  `j` counts the units written to `sd`; the procedure returns it.

The harness `main` maps `t` (length `n`) into `sd` and stores the length in
`m`. -/

/-- The class `[A-Za-z0-9._-]`: the units `symbolDir` keeps. -/
def Allowed (c : Int) : Prop :=
  (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 46 ∨ c = 95 ∨ c = 45

/-- `Allowed`, as the encoding's test. -/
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
  locals := ["x"]
  body :=
    "x" ::= CALL "symbolDir" [G "n"] ;;
    G "m" ::= V "x"

def prog : Program where
  ints := ["n", "m"]
  arrays := [("t", G "n"), ("sd", G "n")]
  procs := [("main", main), ("symbolDir", symbolDir)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Symbol folder names hold only ASCII letters, digits, dots, underscores
and hyphens".  `Assumes: the symbol is any string`.

`pre`: `n ≥ 0` and every code unit is in `0..65535` (any JavaScript string).
`post`: the folder name `sd[0..m)` has `0 ≤ m ≤ n` units, each in `A-Z`,
`a-z`, `0-9`, `.`, `_` or `-`. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧
    ∀ k : Nat, k < (σ.arr "t").length → 0 ≤ (σ.arr "t").getD k 0 ∧ (σ.arr "t").getD k 0 ≤ 65535
  post := fun σ e =>
    0 ≤ e.state.gv "m" ∧ e.state.gv "m" ≤ σ.gv "n" ∧
      ∀ k : Nat, k < (e.state.gv "m").toNat → Allowed ((e.state.arr "sd").getD k 0)

/-! ## Checks against the tests

The rule's scenario: "Fees.lateFee(int,int)" becomes "Fees.lateFee_int_int_".
Also: a surrogate pair (U+1F600) becomes one `_`; a lone high surrogate, a lone
low one and a low one before a high one become one `_` each; letters, digits,
`.`, `_` and `-` are kept; the empty string stays empty.  `post` accepts the
scenario's result and rejects a name with a `/`. -/

def codes (s : String) : List Int := s.toList.map (fun c => (c.toNat : Int))

def input (ts : List Int) : State :=
  mkEntry prog (vals [("n", ts.length)]) (arrs [("t", ts)])

/-- `sd[0..m)` after running `main` on `ts`, or `none` on a fault. -/
def result (ts : List Int) : Option (List Int) :=
  match runMain prog 2000 (input ts) [] with
  | .done (.ok e, _) => some ((e.state.arr "sd").take (e.state.gv "m").toNat)
  | _ => none

example : result (codes "Fees.lateFee(int,int)") = some (codes "Fees.lateFee_int_int_") := by decide
example : result [55357, 56832] = some [95] := by decide
example : result [55357] = some [95] := by decide
example : result [55357, 97] = some [95, 97] := by decide
example : result [56832, 55357, 56832] = some [95, 95] := by decide
example : result (codes "aZ09._-") = some (codes "aZ09._-") := by decide
example : result [] = some [] := by decide

def final (ts sd : List Int) : State :=
  ((input ts).updGVar "m" sd.length).updArr "sd" sd

example : spec.post (input (codes "a/b")) (.ok (final (codes "a/b") (codes "a_b"))) := by
  simp only [spec, Allowed]; decide
example : ¬ spec.post (input (codes "a/b")) (.ok (final (codes "a/b") (codes "a/b"))) := by
  simp only [spec, Allowed]; decide

/-! ## Proof

The contract of `symbolDir` (shared by the three runs on `paths.ts`): it changes
only `sd`, returns `0 ≤ v ≤ n` (at least one unit for a non-empty symbol), every
unit of `sd[0..v)` is in the class, and either `sd[0..v)` is `t[0..n)` unchanged
or it holds an underscore. -/

/-- Every unit of `xs[0..m)` is in the class. -/
@[irreducible] def Ok (xs : List Int) (m : Nat) : Prop :=
  ∀ k, k < m → Allowed (xs[k]?.getD 0)

/-- `xs[0..j)` is `t[0..j)` and `i = j`, or `xs[0..j)` holds an underscore. -/
@[irreducible] def Same (xs t : List Int) (i j : Int) : Prop :=
  (i = j ∧ ∀ k : Nat, k < j.toNat → xs[k]?.getD 0 = t[k]?.getD 0) ∨
    ∃ k : Nat, k < j.toNat ∧ xs[k]?.getD 0 = 95

def symbolDirSpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ (i.1.arrs "t").length ∧
      i.2.headD 0 ≤ (i.1.arrs "sd").length)
    fun i v γ' => γ'.vars = i.1.vars ∧ γ'.arrs "t" = i.1.arrs "t" ∧
      (γ'.arrs "sd").length = (i.1.arrs "sd").length ∧
      0 ≤ v ∧ v ≤ i.2.headD 0 ∧ (0 < i.2.headD 0 → 0 < v) ∧ Ok (γ'.arrs "sd") v.toNat ∧
      Same (γ'.arrs "sd") (i.1.arrs "t") (i.2.headD 0) v

def specs : List (PName × Contract) := [("symbolDir", symbolDirSpec)]

theorem gs (l : List Int) (i k : Nat) (v : Int) (hi : i < l.length) :
    (l.set i v)[k]?.getD 0 = if i = k then v else l[k]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : i = k
  · subst h; simp [hi]
  · simp [h]

theorem ok_push (xs : List Int) (j : Int) (m : Nat) (v : Int) (hj : j.toNat < xs.length)
    (h : Ok xs j.toNat) (hv : Allowed v) (hm : m = j.toNat + 1) : Ok (xs.set j.toNat v) m := by
  subst hm
  unfold Ok at h ⊢
  intro k hk
  rw [gs _ _ _ _ hj]
  by_cases e : j.toNat = k
  · rw [if_pos e]; exact hv
  · rw [if_neg e]; exact h k (by omega)

theorem same_copy (xs t : List Int) (i j i' j' v : Int) (hj0 : 0 ≤ j) (hj : j.toNat < xs.length)
    (h : Same xs t i j) (hv : v = t[i.toNat]?.getD 0) (hi : i' = i + 1) (hj' : j' = j + 1) :
    Same (xs.set j.toNat v) t i' j' := by
  subst hi hj' hv
  unfold Same at h ⊢
  rcases h with ⟨hij, hc⟩ | ⟨k, hk, h95⟩
  · left
    refine ⟨by omega, fun k hk => ?_⟩
    rw [gs _ _ _ _ hj]
    by_cases e : j.toNat = k
    · rw [if_pos e, ← e, hij]
    · rw [if_neg e]; exact hc k (by omega)
  · right
    refine ⟨k, by omega, ?_⟩
    rw [gs _ _ _ _ hj, if_neg (by omega)]; exact h95

theorem same_95 (xs t : List Int) (i' j j' : Int) (hj0 : 0 ≤ j) (hj : j.toNat < xs.length)
    (hj' : j' = j + 1) : Same (xs.set j.toNat 95) t i' j' := by
  subst hj'
  unfold Same
  right
  refine ⟨j.toNat, by omega, ?_⟩
  rw [gs _ _ _ _ hj, if_pos rfl]

/-- Loop invariant: `i` units read, `j` written, all in the class. -/
def inv (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "t" = γ.arrs "t" ∧ (τ.arr "sd").length = (γ.arrs "sd").length ∧
    τ.lv "n" = n ∧ 0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ τ.lv "i" ∧ τ.lv "i" ≤ n ∧
    (0 < τ.lv "i" → 0 < τ.lv "j") ∧ Ok (τ.arr "sd") (τ.lv "j").toNat ∧
    Same (τ.arr "sd") (γ.arrs "t") (τ.lv "i") (τ.lv "j")

set_option maxHeartbeats 4000000 in
theorem body_symbolDir :
    ProcWp (specContracts prog.table specs) symbolDirSpec prog.table "symbolDir" := by
  refine ⟨symbolDir, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [n], _ =>
    obtain ⟨hn, hnt, hnsd⟩ := hpre
    simp only [List.headD_cons] at hn hnt hnsd
    simp only [symbolDir, symbolDirSpec]
    wp_steps
    wp_while inv γ n
    case init =>
      wp_eval [inv]
      and_intros
      all_goals first | rfl | omega | skip
      · unfold Ok; intro k hk; omega
      · unfold Same; left; exact ⟨rfl, fun k hk => by omega⟩
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hv, ht, hsd, hnv, hj0, hji, hin, hpos, hok, hsame⟩ hg
      wp_eval at hg hnv hj0 hji hin hpos hok hsame ht hsd hv
      have hi0 : 0 ≤ l "i" := by omega
      have hb : (l "i").toNat < (g.arrs "t").length := by rw [ht]; omega
      have hjlt : (l "j").toNat < (g.arrs "sd").length := by rw [hsd]; omega
      wp_step [hi0, hb]
      simp only [allowed]
      wp_if h
      · wp_steps [hj0, hjlt]
        wp_eval [inv]
        and_intros
        all_goals first | rfl | omega | assumption | skip
        · exact ok_push _ _ _ _ hjlt hok (by unfold Allowed; omega) (by omega)
        · exact same_copy _ _ _ _ _ _ _ hj0 hjlt hsame (by rw [ht]) (by omega) (by omega)
      · wp_step [hj0, hjlt]
        wp_step [hj0, hjlt]
        wp_step
        wp_step
        wp_if h2
        · have hi1 : 0 ≤ l "i" + 1 := by omega
          have hb2 : (l "i" + 1).toNat < (g.arrs "t").length := by rw [ht]; omega
          wp_step [hi1, hb2]
          wp_if h3
          all_goals
            wp_steps
            wp_eval [inv]
            and_intros
            all_goals first | rfl | omega | assumption | skip
            · exact ok_push _ _ _ _ hjlt hok (by unfold Allowed; omega) (by omega)
            · exact same_95 _ _ _ _ _ hj0 hjlt (by omega)
        · wp_steps
          wp_eval [inv]
          and_intros
          all_goals first | rfl | omega | assumption | skip
          · exact ok_push _ _ _ _ hjlt hok (by unfold Allowed; omega) (by omega)
          · exact same_95 _ _ _ _ _ hj0 hjlt (by omega)
    case exit =>
      rintro ⟨g, l⟩ ⟨hv, ht, hsd, hnv, hj0, hji, hin, hpos, hok, hsame⟩ hg
      wp_eval at hg hnv hj0 hji hin hpos hok hsame ht hsd hv
      have hin' : l "i" = n := by omega
      rw [hin'] at hsame hpos
      wp_steps
      wp_eval
      and_intros
      all_goals first | rfl | omega | assumption | skip

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_symbolDir
  · cases hs

/-! ## The theorem -/

theorem symbolDir_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have ht := hlen "t"
  have hsd := hlen "sd"
  simp [prog, findSize, evalExpr] at ht hsd
  simp only [spec] at hpre
  obtain ⟨hn, -⟩ := hpre
  wp_eval at hn
  have hti : ((contents ⟨"t"⟩).length : Int) = gv ⟨"n"⟩ := by rw [ht]; exact Int.toNat_of_nonneg hn
  have hsdi : ((contents ⟨"sd"⟩).length : Int) = gv ⟨"n"⟩ := by
    rw [hsd]; exact Int.toNat_of_nonneg hn
  simp only [main]
  wp_call
  case pre => wp_eval; omega
  case post =>
    intro v γ₁ ⟨hvars, ht1, hsd1, hv0, hvn, hpos, hok, hsame⟩
    try wp_eval at hvars ht1 hsd1 hvn hpos hok hsame
    try simp only [List.headD_cons] at hvn hpos hsame
    unfold Ok at hok
    wp_steps
    simp only [spec]
    wp_eval
    refine ⟨hv0, ?_, fun k hk => ?_⟩
    · omega
    · have := hok k hk
      first
        | exact this
        | (simp only [List.getD_eq_getElem?_getD]; exact this)
        | (simpa [List.getD_eq_getElem?_getD] using this)

end Leadline.SymbolDir
