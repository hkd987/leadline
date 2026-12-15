/-
Rule "A rule key gives back its symbol and rule id" (pattern `round-trip`) for
`ruleKey` in `packages/core/src/gherkin.ts`: splitting the key at its last `#`
gives back the symbol and the rule id, when the rule id holds no `#`.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.RuleKey

open LHL LHL.WP LHL.Interp

/-! ## Encoding

A string is a global array of its UTF-16 code units, with its length: the
symbol is `s` (length `ns`), the rule id `r` (length `nr`).  `ruleKey` reads
only these two fields of its argument.

`` `${rule.symbol}#${rule.ruleId}` `` writes the key into `k`: the first loop
copies `s` to `k[0..ns)`, then `#` (35) goes to `k[ns]`, and the second loop
copies `r` to `k[ns + 1 ..)`.  The procedure returns the key's length
`ns + 1 + nr`; the harness `main` stores it in `nk`.  `k` is declared with
exactly that length. -/

def ruleKey : Proc where
  params := ["ns", "nr"]
  locals := ["i"]
  body :=
    "i" ::= 0 ;;
    WHILE (V "i" <? V "ns") (A "k" (V "i") ::= A "s" (V "i") ;; "i" ::= V "i" + 1) ;;
    A "k" (V "ns") ::= 35 ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? V "nr") (A "k" (V "ns" + 1 + V "i") ::= A "r" (V "i") ;; "i" ::= V "i" + 1) ;;
    RETURN (V "ns" + 1 + V "nr")

def main : Proc where
  params := []
  locals := ["m"]
  body :=
    "m" ::= CALL "ruleKey" [G "ns", G "nr"] ;;
    G "nk" ::= V "m"

def prog : Program where
  ints := ["ns", "nr", "nk"]
  arrays := [("s", G "ns"), ("r", G "nr"), ("k", G "ns" + 1 + G "nr")]
  procs := [("main", main), ("ruleKey", ruleKey)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "A rule key gives back its symbol and rule id" (`round-trip`).
`Assumes: the rule id holds no "#"`.

The harness splits the key back into its parts at its last `#`, as
`key.slice(0, p)` and `key.slice(p + 1)` with `p = key.lastIndexOf('#')`
(`splitKey`; `none` when the key holds no `#`).  The symbol may hold `#`.

`pre`: `ns ≥ 0`, `nr ≥ 0`, and no code unit of the rule id is 35.  `post`:
splitting the key `k[0..nk)` gives back the symbol and the rule id the call
started from. -/

/-- The parts before and after the last 35 (`#`) of `xs`, or `none` if it holds none. -/
def splitKey : List Int → Option (List Int × List Int)
  | [] => none
  | x :: rest =>
    match splitKey rest with
    | some (a, b) => some (x :: a, b)
    | none => if x = 35 then some ([], rest) else none

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "ns" ∧ 0 ≤ σ.gv "nr" ∧ ∀ x ∈ σ.arr "r", x ≠ 35
  post := fun σ e =>
    splitKey ((e.state.arr "k").take (e.state.gv "nk").toNat) = some (σ.arr "s", σ.arr "r")

/-! ## Checks against the tests

The rule's scenario: "Fees.lateFee(int)" and "late-fee-never-decreases" give
"Fees.lateFee(int)#late-fee-never-decreases", which splits back into the two.
Also: a symbol holding `#` still comes back; empty parts give "#".  Outside
`pre`, a rule id holding `#` does not come back.  `post` accepts the
scenario's key and rejects a key without `#` or with a changed part. -/

def codes (s : String) : List Int := s.toList.map (fun c => (c.toNat : Int))

def input (s r : List Int) : State :=
  mkEntry prog (vals [("ns", s.length), ("nr", r.length)]) (arrs [("s", s), ("r", r)])

/-- `k[0..nk)` after running `main` on `s` and `r`, or `none` on a fault. -/
def result (s r : List Int) : Option (List Int) :=
  match runMain prog 1000 (input s r) [] with
  | .done (.ok e, _) => some ((e.state.arr "k").take (e.state.gv "nk").toNat)
  | _ => none

example : result (codes "Fees.lateFee(int)") (codes "late-fee-never-decreases") =
    some (codes "Fees.lateFee(int)#late-fee-never-decreases") := by decide
example : splitKey (codes "Fees.lateFee(int)#late-fee-never-decreases") =
    some (codes "Fees.lateFee(int)", codes "late-fee-never-decreases") := by decide
example : result (codes "Fees#lateFee") (codes "x") = some (codes "Fees#lateFee#x") := by decide
example : splitKey (codes "Fees#lateFee#x") = some (codes "Fees#lateFee", codes "x") := by decide
example : result [] [] = some [35] := by decide
example : splitKey [35] = some ([], []) := by decide
example : result (codes "f") (codes "a#b") = some (codes "f#a#b") := by decide
example : splitKey (codes "f#a#b") = some (codes "f#a", codes "b") := by decide

def final (s r k : List Int) : State := ((input s r).updGVar "nk" k.length).updArr "k" k

example : spec.post (input (codes "f") (codes "x")) (.ok (final (codes "f") (codes "x") (codes "f#x"))) := by
  simp only [spec]; decide
example : ¬ spec.post (input (codes "f") (codes "x")) (.ok (final (codes "f") (codes "x") (codes "fx"))) := by
  simp only [spec]; decide
example : ¬ spec.post (input (codes "f") (codes "x")) (.ok (final (codes "f") (codes "x") (codes "f#y"))) := by
  simp only [spec]; decide
example : ¬ spec.pre (input (codes "f") (codes "a#b")) := by simp only [spec]; decide

/-! ## Proof -/

/-- `xs[off + q] = src[q]` below `k`. -/
def Put (xs src : List Int) (off k : Nat) : Prop :=
  ∀ q, q < k → xs[off + q]?.getD 0 = src[q]?.getD 0

theorem gs (l : List Int) (i k : Nat) (v : Int) (hi : i < l.length) :
    (l.set i v)[k]?.getD 0 = if i = k then v else l[k]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : i = k
  · subst h; simp [hi]
  · simp [h]

theorem put_set (xs src : List Int) (off k m i : Nat) (v : Int) (hi : i < xs.length)
    (h : Put xs src off k) (hik : i = off + k) (hm : m = k + 1) (hv : v = src[k]?.getD 0) :
    Put (xs.set i v) src off m := by
  subst hik hm hv
  intro q hq
  rw [gs _ _ _ _ hi]
  by_cases e : off + k = off + q
  · rw [if_pos e, show q = k by omega]
  · rw [if_neg e]; exact h q (by omega)

theorem put_set_out (xs src : List Int) (off k i : Nat) (v : Int) (hi : i < xs.length)
    (h : Put xs src off k) (hout : off + k ≤ i) : Put (xs.set i v) src off k := by
  intro q hq
  rw [gs _ _ _ _ hi, if_neg (by omega)]; exact h q hq

theorem ext_getD (a b : List Int) (hl : a.length = b.length)
    (h : ∀ q, q < a.length → a[q]?.getD 0 = b[q]?.getD 0) : a = b := by
  apply List.ext_getElem hl
  intro q h1 h2
  have := h q h1
  rwa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some,
    Option.getD_some] at this

theorem key_eq (k s r : List Int) (hk : k.length = s.length + 1 + r.length)
    (h1 : Put k s 0 s.length) (h2 : k[s.length]?.getD 0 = 35)
    (h3 : Put k r (s.length + 1) r.length) : k = s ++ 35 :: r := by
  refine ext_getD _ _ (by simp; omega) (fun q hq => ?_)
  rw [List.getElem?_append]
  by_cases hq1 : q < s.length
  · rw [if_pos hq1]; have := h1 q hq1; rwa [Nat.zero_add] at this
  · rw [if_neg hq1]
    by_cases hq2 : q = s.length
    · subst hq2; simpa using h2
    · have := h3 (q - s.length - 1) (by omega)
      rw [show s.length + 1 + (q - s.length - 1) = q by omega] at this
      rw [this, List.getElem?_cons, if_neg (by omega)]

theorem splitKey_none (r : List Int) (h : ∀ x ∈ r, x ≠ 35) : splitKey r = none := by
  induction r with
  | nil => rfl
  | cons x rest ih =>
    have hx : x ≠ 35 := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    simp [splitKey, hr, hx]

theorem splitKey_key (s r : List Int) (h : ∀ x ∈ r, x ≠ 35) :
    splitKey (s ++ 35 :: r) = some (s, r) := by
  induction s with
  | nil => simp [splitKey, splitKey_none r h]
  | cons x s ih => simp [splitKey, ih]

def ruleKeySpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ 0 ≤ i.2.tail.headD 0 ∧
      (i.1.arrs "s").length = (i.2.headD 0).toNat ∧
      (i.1.arrs "r").length = (i.2.tail.headD 0).toNat ∧
      (i.1.arrs "k").length = (i.2.headD 0 + 1 + i.2.tail.headD 0).toNat)
    fun i v γ' => γ'.vars = i.1.vars ∧ v = i.2.headD 0 + 1 + i.2.tail.headD 0 ∧
      (γ'.arrs "k").length = (i.1.arrs "k").length ∧
      γ'.arrs "k" = i.1.arrs "s" ++ 35 :: i.1.arrs "r"

def specs : List (PName × Contract) := [("ruleKey", ruleKeySpec)]

/-- First loop: `k[0..i)` holds `s[0..i)`. -/
def K1 (γ : GlobalState) (ns nr : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "s" = γ.arrs "s" ∧ τ.arr "r" = γ.arrs "r" ∧
    (τ.arr "k").length = (γ.arrs "k").length ∧ τ.lv "ns" = ns ∧ τ.lv "nr" = nr ∧
    0 ≤ τ.lv "i" ∧ τ.lv "i" ≤ ns ∧ Put (τ.arr "k") (γ.arrs "s") 0 (τ.lv "i").toNat

/-- Second loop: `k` holds `s`, then 35, then `r[0..i)`. -/
def K2 (γ : GlobalState) (ns nr : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "s" = γ.arrs "s" ∧ τ.arr "r" = γ.arrs "r" ∧
    (τ.arr "k").length = (γ.arrs "k").length ∧ τ.lv "ns" = ns ∧ τ.lv "nr" = nr ∧
    Put (τ.arr "k") (γ.arrs "s") 0 ns.toNat ∧ (τ.arr "k")[ns.toNat]?.getD 0 = 35 ∧
    0 ≤ τ.lv "i" ∧ τ.lv "i" ≤ nr ∧ Put (τ.arr "k") (γ.arrs "r") (ns.toNat + 1) (τ.lv "i").toNat

set_option maxHeartbeats 1000000 in
theorem body_ruleKey :
    ProcWp (specContracts prog.table specs) ruleKeySpec prog.table "ruleKey" := by
  refine ⟨ruleKey, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [ns, nr], _ =>
    obtain ⟨hns, hnr, hs, hr, hk⟩ := hpre
    simp only [List.headD_cons, List.tail_cons] at hns hnr hs hr hk
    simp only [ruleKey, ruleKeySpec]
    wp_steps
    wp_while K1 γ ns nr
    case init =>
      wp_eval [K1]
      and_intros
      all_goals first | rfl | omega | (intro q hq; omega)
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hv, hsg, hrg, hkl, hnsv, hnrv, hi0, hin, hc⟩ hg
      wp_eval at hg hnsv hnrv hi0 hin hc hsg hrg hkl hv
      have hb : (l "i").toNat < (g.arrs "s").length := by rw [hsg]; omega
      have hw : (l "i").toNat < (g.arrs "k").length := by rw [hkl]; omega
      wp_steps [hi0, hb, hw]
      wp_eval [K1]
      and_intros
      all_goals first | rfl | omega | assumption | skip
      all_goals exact put_set _ _ 0 _ _ _ _ hw hc (by omega) (by omega) (by rw [hsg])
    case exit =>
      rintro ⟨g, l⟩ ⟨hv, hsg, hrg, hkl, hnsv, hnrv, hi0, hin, hc⟩ hg
      wp_eval at hg hnsv hnrv hi0 hin hc hsg hrg hkl hv
      have hn0 : 0 ≤ l "ns" := by omega
      have hw : (l "ns").toNat < (g.arrs "k").length := by rw [hkl]; omega
      wp_steps [hn0, hw]
      wp_while K2 γ ns nr
      case init =>
        wp_eval [K2]
        and_intros
        all_goals first | rfl | omega | assumption | (intro q hq; omega) | skip
        all_goals first
          | exact put_set_out _ _ 0 _ _ _ hw (by rwa [show ns.toNat = (l "i").toNat by omega]) (by omega)
          | (rw [gs _ _ _ _ hw, if_pos (by omega)])
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨g, l⟩ ⟨hv, hsg, hrg, hkl, hnsv, hnrv, hcs, h35, hi0, hin, hc⟩ hg
        wp_eval at hg hnsv hnrv hcs h35 hi0 hin hc hsg hrg hkl hv
        have hb : (l "i").toNat < (g.arrs "r").length := by rw [hrg]; omega
        have hw0 : 0 ≤ l "ns" + 1 + l "i" := by omega
        have hw : (l "ns" + 1 + l "i").toNat < (g.arrs "k").length := by rw [hkl]; omega
        wp_steps [hi0, hb, hw0, hw]
        wp_eval [K2]
        and_intros
        all_goals first | rfl | omega | assumption | skip
        all_goals first
          | exact put_set _ _ _ _ _ _ _ hw hc (by omega) (by omega) (by rw [hrg])
          | exact put_set_out _ _ 0 _ _ _ hw hcs (by omega)
          | (rw [gs _ _ _ _ hw, if_neg (by omega)]; exact h35)
      case exit =>
        rintro ⟨g, l⟩ ⟨hv, hsg, hrg, hkl, hnsv, hnrv, hcs, h35, hi0, hin, hc⟩ hg
        wp_eval at hg hnsv hnrv hcs h35 hi0 hin hc hsg hrg hkl hv
        wp_steps
        wp_eval
        refine ⟨hv, by omega, hkl, ?_⟩
        have hil : (l "i").toNat = (γ.arrs "r").length := by omega
        rw [hil, ← hs] at hc
        rw [← hs] at hcs h35
        exact key_eq _ _ _ (by omega) hcs h35 hc

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_ruleKey
  · cases hs

/-! ## The theorem -/

theorem ruleKey_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hs := hlen "s"
  have hr := hlen "r"
  have hk := hlen "k"
  simp [prog, findSize, evalExpr, IntBinOp.apply] at hs hr hk
  simp only [spec] at hpre
  obtain ⟨hns, hnr, hno⟩ := hpre
  wp_eval at hns hnr
  simp only [main]
  wp_call
  case pre => wp_eval; and_intros <;> omega
  case post =>
    intro v γ₁ ⟨hvars, hv, hklen, hk1⟩
    subst hv
    try wp_eval at hvars hklen hk1
    wp_steps
    simp only [spec]
    wp_eval
    rw [List.take_of_length_le (by rw [hklen, hk]; try exact Nat.le_refl _), hk1]
    exact splitKey_key _ _ hno

end Leadline.RuleKey
