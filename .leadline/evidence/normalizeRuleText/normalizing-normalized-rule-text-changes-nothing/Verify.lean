/-
Leadline dogfood run: `normalizeRuleText` in `packages/core/src/text.ts` (copied
unchanged as `text.ts`), against the rule "Normalizing normalized rule text
changes nothing" (pattern: idempotent).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.NormalizeRuleText

open LHL LHL.WP LHL.Interp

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

/-! ## Checks against the tests

The rule's scenario: "  The fee   is never    negative  " normalizes to
"The fee is never negative" (25 units), and again to the same.  Also: tabs,
no-break and ideographic spaces and a byte-order mark collapse; white space
only and the empty string give the empty string.  `post` accepts the
scenario's result and rejects a second pass that changes a unit. -/

def codes (s : String) : List Int := s.toList.map (fun c => (c.toNat : Int))

def input (ts : List Int) : State :=
  mkEntry prog (vals [("n", ts.length)]) (arrs [("t", ts)])

/-- `(u[0..m1), w[0..m2))` after running `main` on `ts`, or `none` on a fault. -/
def result (ts : List Int) : Option (List Int × List Int) :=
  match runMain prog 5000 (input ts) [] with
  | .done (.ok e, _) => some (((e.state.arr "u").take (e.state.gv "m1").toNat),
      ((e.state.arr "w").take (e.state.gv "m2").toNat))
  | _ => none

example : result (codes "  The fee   is never    negative  ") =
    some (codes "The fee is never negative", codes "The fee is never negative") := by decide
example : result [9, 32, 97, 160, 160, 98, 12288, 65279] = some ([97, 32, 98], [97, 32, 98]) := by decide
example : result [32, 9, 10] = some ([], []) := by decide
example : result [] = some ([], []) := by decide

def final (ts us ws : List Int) : State :=
  ((((input ts).updGVar "m1" us.length).updGVar "m2" ws.length).updArr "u" us).updArr "w" ws

example : spec.post (input []) (.ok (final (codes " a  b ") [97, 32, 98] [97, 32, 98])) := by
  simp only [spec]; decide
example : ¬ spec.post (input []) (.ok (final (codes " a  b ") [97, 32, 98] [97, 32, 99])) := by
  simp only [spec]; decide


/-! ## Proof -/

/-- The set `isWs` tests, as a proposition. -/
def IsWs (c : Int) : Prop :=
  c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 32 ∨ c = 160 ∨ c = 5760 ∨
    (8192 ≤ c ∧ c ≤ 8202) ∨ c = 8232 ∨ c = 8233 ∨ c = 8239 ∨ c = 8287 ∨ c = 12288 ∨ c = 65279

theorem gs (l : List Int) (i k : Nat) (v : Int) (hi : i < l.length) :
    (l.set i v)[k]?.getD 0 = if i = k then v else l[k]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : i = k
  · subst h; simp [hi]
  · simp [h]

/-- Collapsed: every unit of `xs[0..m)` is a space or not white space, and no two spaces touch. -/
@[irreducible] def Sp (xs : List Int) (m : Nat) : Prop :=
  (∀ k, k < m → xs[k]?.getD 0 = 32 ∨ ¬ IsWs (xs[k]?.getD 0)) ∧
    (∀ k, k + 1 < m → xs[k]?.getD 0 = 32 → xs[k + 1]?.getD 0 ≠ 32)

/-- Normalized: collapsed, and no white space at either end. -/
@[irreducible] def NF (xs : List Int) (m : Nat) : Prop :=
  Sp xs m ∧ (0 < m → ¬ IsWs (xs[0]?.getD 0) ∧ ¬ IsWs (xs[m - 1]?.getD 0))

/-- `xs[q] = src[a + q]` below `k`. -/
def Copied (xs src : List Int) (a k : Nat) : Prop :=
  ∀ q, q < k → xs[q]?.getD 0 = src[a + q]?.getD 0

theorem sp_push (xs : List Int) (j m : Nat) (v : Int) (hj : j < xs.length) (hsp : Sp xs j)
    (hv : v = 32 ∨ ¬ IsWs v) (hadj : v = 32 → j = 0 ∨ xs[j - 1]?.getD 0 ≠ 32) (hm : m = j + 1) :
    Sp (xs.set j v) m := by
  subst hm
  unfold Sp at hsp ⊢
  refine ⟨fun k hk => ?_, fun k hk h32 => ?_⟩
  · rw [gs _ _ _ _ hj]
    by_cases e : j = k
    · rw [if_pos e]; exact hv
    · rw [if_neg e]; exact hsp.1 k (by omega)
  · rw [gs _ _ _ _ hj] at h32
    rw [gs _ _ _ _ hj]
    by_cases e1 : j = k
    · omega
    · rw [if_neg e1] at h32
      by_cases e2 : j = k + 1
      · rw [if_pos e2]
        intro hv32
        rcases hadj hv32 with h0 | hne
        · omega
        · apply hne
          rw [show j - 1 = k by omega]
          exact h32
      · rw [if_neg e2]; exact hsp.2 k (by omega) h32

theorem copied_set (xs src : List Int) (a k k' m i : Nat) (v : Int) (hk : k < xs.length)
    (h : Copied xs src a k') (hk' : k' = k) (hi : i = a + k) (hm : m = k + 1)
    (hv : v = src[i]?.getD 0) : Copied (xs.set k v) src a m := by
  rw [hk'] at h
  subst hi hm hv
  intro q hq
  rw [gs _ _ _ _ hk]
  by_cases e : k = q
  · rw [if_pos e, e]
  · rw [if_neg e]; exact h q (by omega)

theorem nf_of_copied (xs tmp : List Int) (a b j k m : Nat) (hab : a ≤ b) (hbj : b ≤ j)
    (hsp : Sp tmp j) (ha : a < b → ¬ IsWs (tmp[a]?.getD 0)) (hb : a < b → ¬ IsWs (tmp[b - 1]?.getD 0))
    (hc : Copied xs tmp a k) (hk : k = b - a) (hm : m = b - a) : NF xs m := by
  subst hk hm
  unfold NF Sp
  unfold Sp at hsp
  refine ⟨⟨fun q hq => ?_, fun q hq h32 => ?_⟩, fun h0 => ⟨?_, ?_⟩⟩
  · rw [hc q hq]; exact hsp.1 (a + q) (by omega)
  · rw [hc q (by omega)] at h32
    rw [hc (q + 1) hq]
    exact hsp.2 (a + q) (by omega) h32
  · rw [hc 0 h0]; exact ha (by omega)
  · rw [hc (b - a - 1) (by omega), show a + (b - a - 1) = b - 1 by omega]; exact hb (by omega)

theorem ws32 : IsWs 32 := by unfold IsWs; omega

def normASpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ (i.1.arrs "t").length ∧
      i.2.headD 0 ≤ (i.1.arrs "tmp").length ∧ i.2.headD 0 ≤ (i.1.arrs "u").length)
    fun i v γ' => 0 ≤ v ∧ v ≤ i.2.headD 0 ∧ γ'.vars = i.1.vars ∧
      (γ'.arrs "u").length = (i.1.arrs "u").length ∧
      (γ'.arrs "tmp").length = (i.1.arrs "tmp").length ∧ γ'.arrs "w" = i.1.arrs "w" ∧
      NF (γ'.arrs "u") v.toNat

def normBSpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ (i.1.arrs "u").length ∧
      i.2.headD 0 ≤ (i.1.arrs "tmp").length ∧ i.2.headD 0 ≤ (i.1.arrs "w").length ∧
      NF (i.1.arrs "u") (i.2.headD 0).toNat)
    fun i v γ' => v = i.2.headD 0 ∧ γ'.vars = i.1.vars ∧ γ'.arrs "u" = i.1.arrs "u" ∧
      Copied (γ'.arrs "w") (i.1.arrs "u") 0 v.toNat

def specs : List (PName × Contract) := [("normA", normASpec), ("normB", normBSpec)]

/-! ### The first call: its result is normalized -/

def A1 (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "t" = γ.arrs "t" ∧ τ.arr "u" = γ.arrs "u" ∧
    τ.arr "w" = γ.arrs "w" ∧ (τ.arr "tmp").length = (γ.arrs "tmp").length ∧
    τ.lv "n" = n ∧ 0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ τ.lv "i" ∧ τ.lv "i" ≤ n ∧
    (τ.lv "run" = 0 ∨ τ.lv "run" = 1) ∧
    (τ.lv "run" = 1 → 0 < τ.lv "j" ∧ (τ.arr "tmp")[(τ.lv "j" - 1).toNat]?.getD 0 = 32) ∧
    (τ.lv "run" = 0 → τ.lv "j" = 0 ∨ (τ.arr "tmp")[(τ.lv "j" - 1).toNat]?.getD 0 ≠ 32) ∧
    Sp (τ.arr "tmp") (τ.lv "j").toNat

def A2 (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "t" = γ.arrs "t" ∧ τ.arr "u" = γ.arrs "u" ∧
    τ.arr "w" = γ.arrs "w" ∧ (τ.arr "tmp").length = (γ.arrs "tmp").length ∧
    τ.lv "n" = n ∧ 0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ n ∧ Sp (τ.arr "tmp") (τ.lv "j").toNat ∧
    0 ≤ τ.lv "a" ∧ τ.lv "a" ≤ τ.lv "j" ∧ (τ.lv "done" = 0 ∨ τ.lv "done" = 1) ∧
    (τ.lv "done" = 1 → τ.lv "a" < τ.lv "j" ∧ ¬ IsWs ((τ.arr "tmp")[(τ.lv "a").toNat]?.getD 0))

def A3 (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "t" = γ.arrs "t" ∧ τ.arr "u" = γ.arrs "u" ∧
    τ.arr "w" = γ.arrs "w" ∧ (τ.arr "tmp").length = (γ.arrs "tmp").length ∧
    τ.lv "n" = n ∧ 0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ n ∧ Sp (τ.arr "tmp") (τ.lv "j").toNat ∧
    0 ≤ τ.lv "a" ∧ τ.lv "a" ≤ τ.lv "b" ∧ τ.lv "b" ≤ τ.lv "j" ∧
    (τ.lv "a" < τ.lv "j" → ¬ IsWs ((τ.arr "tmp")[(τ.lv "a").toNat]?.getD 0)) ∧
    (τ.lv "done" = 0 ∨ τ.lv "done" = 1) ∧
    (τ.lv "done" = 1 → τ.lv "a" < τ.lv "b" ∧ ¬ IsWs ((τ.arr "tmp")[(τ.lv "b" - 1).toNat]?.getD 0))

def A4 (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "t" = γ.arrs "t" ∧ (τ.arr "u").length = (γ.arrs "u").length ∧
    τ.arr "w" = γ.arrs "w" ∧ (τ.arr "tmp").length = (γ.arrs "tmp").length ∧
    τ.lv "n" = n ∧ 0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ n ∧ Sp (τ.arr "tmp") (τ.lv "j").toNat ∧
    0 ≤ τ.lv "a" ∧ τ.lv "a" ≤ τ.lv "b" ∧ τ.lv "b" ≤ τ.lv "j" ∧
    (τ.lv "a" < τ.lv "b" → ¬ IsWs ((τ.arr "tmp")[(τ.lv "a").toNat]?.getD 0)) ∧
    (τ.lv "a" < τ.lv "b" → ¬ IsWs ((τ.arr "tmp")[(τ.lv "b" - 1).toNat]?.getD 0)) ∧
    0 ≤ τ.lv "k" ∧ τ.lv "k" ≤ τ.lv "b" - τ.lv "a" ∧
    Copied (τ.arr "u") (τ.arr "tmp") (τ.lv "a").toNat (τ.lv "k").toNat

set_option maxHeartbeats 4000000 in
theorem body_normA :
    ProcWp (specContracts prog.table specs) normASpec prog.table "normA" := by
  refine ⟨normA, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [n], _ =>
    obtain ⟨hn, hnt, hntmp, hnu⟩ := hpre
    simp only [List.headD_cons] at hn hnt hntmp hnu
    simp only [normA, body, normASpec]
    wp_steps
    wp_while A1 γ n
    case init =>
      wp_eval [A1]
      and_intros
      all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
      all_goals (unfold Sp; exact ⟨fun k hk => by omega, fun k hk => by omega⟩)
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hv, ht, hu, hw, htmp, hnv, hj0, hji, hin, hrun, hr1, hr0, hsp⟩ hg
      wp_eval at hg hnv hj0 hji hin hrun hr1 hr0 hsp ht hu hw htmp hv
      have hb : (l "i").toNat < (g.arrs "t").length := by rw [ht]; omega
      have hjlt : (l "j").toNat < (g.arrs "tmp").length := by rw [htmp]; omega
      wp_step [hb]
      simp only [isWs]
      wp_if h
      · try wp_steps
        wp_if hr
        · have hadj : (l "j").toNat = 0 ∨ (g.arrs "tmp")[(l "j").toNat - 1]?.getD 0 ≠ 32 := by
            rcases hr0 (by omega) with h0 | hne
            · left; omega
            · right; rwa [show (l "j").toNat - 1 = (l "j" - 1).toNat by omega]
          wp_steps [hj0, hjlt]
          wp_eval [A1]
          and_intros
          all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
          all_goals first
            | (simp [gs _ _ _ _ hjlt]; done)
            | (simp [hjlt]; done)
            | exact sp_push _ _ _ _ hjlt hsp (Or.inl rfl) (fun _ => hadj) (by omega)
        · obtain ⟨hj1, htj⟩ := hr1 (by omega)
          wp_steps
          wp_eval [A1]
          and_intros
          all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
      · wp_steps [hj0, hjlt]
        wp_eval [A1]
        have hne : ¬ IsWs ((g.arrs "t")[(l "i").toNat]?.getD 0) := by unfold IsWs; omega
        have hne32 : (g.arrs "t")[(l "i").toNat]?.getD 0 ≠ 32 := fun e => hne (e ▸ ws32)
        and_intros
        all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
        all_goals first
          | (simp [gs _ _ _ _ hjlt, hne32]; done)
          | (right; simp [gs _ _ _ _ hjlt]; exact hne32)
          | (simp [hjlt, hne32]; done)
          | exact sp_push _ _ _ _ hjlt hsp (Or.inr hne) (fun e => absurd e hne32) (by omega)
    case exit =>
      rintro ⟨g, l⟩ ⟨hv, ht, hu, hw, htmp, hnv, hj0, hji, hin, hrun, hr1, hr0, hsp⟩ hg
      wp_eval at hg hnv hj0 hji hin hrun hr1 hr0 hsp ht hu hw htmp hv
      wp_steps
      wp_while A2 γ n
      case init =>
        wp_eval [A2]
        and_intros
        all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨g, l⟩ ⟨hv, ht, hu, hw, htmp, hnv, hj0, hjn, hsp, ha0, haj, hd, hd1⟩ hg
        wp_eval at hg hnv hj0 hjn hsp ha0 haj hd hd1 ht hu hw htmp hv
        have hb : (l "a").toNat < (g.arrs "tmp").length := by rw [htmp]; omega
        wp_step [ha0, hb]
        simp only [isWs]
        wp_if h
        · wp_steps
          wp_eval [A2]
          and_intros
          all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
        · wp_steps
          wp_eval [A2]
          and_intros
          all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
      case exit =>
        rintro ⟨g, l⟩ ⟨hv, ht, hu, hw, htmp, hnv, hj0, hjn, hsp, ha0, haj, hd, hd1⟩ hg
        wp_eval at hg hnv hj0 hjn hsp ha0 haj hd hd1 ht hu hw htmp hv
        wp_steps
        wp_while A3 γ n
        case init =>
          wp_eval [A3]
          and_intros
          all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
          all_goals (intro hlt; exact (hd1 (by omega)).2)
        case guard => intro τ _; wp_eval
        case body =>
          rintro ⟨g, l⟩ ⟨hv, ht, hu, hw, htmp, hnv, hj0, hjn, hsp, ha0, hab, hbj, hfirst, hd, hd1⟩ hg
          wp_eval at hg hnv hj0 hjn hsp ha0 hab hbj hfirst hd hd1 ht hu hw htmp hv
          have hb0 : 0 ≤ l "b" - 1 := by omega
          have hb : (l "b" - 1).toNat < (g.arrs "tmp").length := by rw [htmp]; omega
          wp_step [hb0, hb]
          simp only [isWs]
          wp_if h
          · wp_steps
            wp_eval [A3]
            and_intros
            all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
          · wp_steps
            wp_eval [A3]
            and_intros
            all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
        case exit =>
          rintro ⟨g, l⟩ ⟨hv, ht, hu, hw, htmp, hnv, hj0, hjn, hsp, ha0, hab, hbj, hfirst, hd, hd1⟩ hg
          wp_eval at hg hnv hj0 hjn hsp ha0 hab hbj hfirst hd hd1 ht hu hw htmp hv
          wp_steps
          wp_while A4 γ n
          case init =>
            wp_eval [A4]
            and_intros
            all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
            all_goals first
              | (intro hlt; exact hfirst (by omega))
              | (intro hlt; exact (hd1 (by omega)).2)
          case guard => intro τ _; wp_eval
          case body =>
            rintro ⟨g, l⟩ ⟨hv, ht, hu, hw, htmp, hnv, hj0, hjn, hsp, ha0, hab, hbj, hfa, hfb, hk0, hkb, hc⟩ hg
            wp_eval at hg hnv hj0 hjn hsp ha0 hab hbj hfa hfb hk0 hkb hc ht hu hw htmp hv
            have hr0 : 0 ≤ l "a" + l "k" := by omega
            have hr : (l "a" + l "k").toNat < (g.arrs "tmp").length := by rw [htmp]; omega
            have hw0 : (l "k").toNat < (g.arrs "u").length := by rw [hu]; omega
            wp_steps [hr0, hr, hk0, hw0]
            wp_eval [A4]
            and_intros
            all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
            all_goals exact copied_set _ _ _ _ _ _ _ _ hw0 hc rfl (by omega) (by omega) rfl
          case exit =>
            rintro ⟨g, l⟩ ⟨hv, ht, hu, hw, htmp, hnv, hj0, hjn, hsp, ha0, hab, hbj, hfa, hfb, hk0, hkb, hc⟩ hg
            wp_eval at hg hnv hj0 hjn hsp ha0 hab hbj hfa hfb hk0 hkb hc ht hu hw htmp hv
            wp_steps
            wp_eval
            and_intros
            all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
            all_goals
              exact nf_of_copied _ _ (l "a").toNat (l "b").toNat (l "j").toNat _ _
                (by omega) (by omega) hsp (fun hlt => hfa (by omega))
                (fun hlt => by
                  rw [show (l "b").toNat - 1 = (l "b" - 1).toNat by omega]; exact hfb (by omega))
                hc (by omega) (by omega)

/-! ### The second call: on normalized input it copies -/

def B1 (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "u" = γ.arrs "u" ∧ τ.arr "w" = γ.arrs "w" ∧
    (τ.arr "tmp").length = (γ.arrs "tmp").length ∧
    τ.lv "n" = n ∧ 0 ≤ τ.lv "i" ∧ τ.lv "i" ≤ n ∧ τ.lv "j" = τ.lv "i" ∧
    (τ.lv "run" = 0 ∨ τ.lv "run" = 1) ∧
    (τ.lv "run" = 1 → 0 < τ.lv "i" ∧ (γ.arrs "u")[(τ.lv "i" - 1).toNat]?.getD 0 = 32) ∧
    (τ.lv "run" = 0 → τ.lv "i" = 0 ∨ (γ.arrs "u")[(τ.lv "i" - 1).toNat]?.getD 0 ≠ 32) ∧
    Copied (τ.arr "tmp") (γ.arrs "u") 0 (τ.lv "i").toNat

def B2 (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "u" = γ.arrs "u" ∧ τ.arr "w" = γ.arrs "w" ∧
    (τ.arr "tmp").length = (γ.arrs "tmp").length ∧
    τ.lv "n" = n ∧ τ.lv "j" = n ∧ Copied (τ.arr "tmp") (γ.arrs "u") 0 n.toNat ∧
    τ.lv "a" = 0 ∧ (τ.lv "done" = 0 ∨ τ.lv "done" = 1)

def B3 (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "u" = γ.arrs "u" ∧ τ.arr "w" = γ.arrs "w" ∧
    (τ.arr "tmp").length = (γ.arrs "tmp").length ∧
    τ.lv "n" = n ∧ τ.lv "j" = n ∧ Copied (τ.arr "tmp") (γ.arrs "u") 0 n.toNat ∧
    τ.lv "a" = 0 ∧ τ.lv "b" = n ∧ (τ.lv "done" = 0 ∨ τ.lv "done" = 1)

def B4 (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "u" = γ.arrs "u" ∧ (τ.arr "w").length = (γ.arrs "w").length ∧
    (τ.arr "tmp").length = (γ.arrs "tmp").length ∧
    τ.lv "n" = n ∧ Copied (τ.arr "tmp") (γ.arrs "u") 0 n.toNat ∧
    τ.lv "a" = 0 ∧ τ.lv "b" = n ∧ 0 ≤ τ.lv "k" ∧ τ.lv "k" ≤ n ∧
    Copied (τ.arr "w") (γ.arrs "u") 0 (τ.lv "k").toNat

set_option maxHeartbeats 4000000 in
theorem body_normB :
    ProcWp (specContracts prog.table specs) normBSpec prog.table "normB" := by
  refine ⟨normB, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [n], _ =>
    obtain ⟨hn, hnu, hntmp, hnw, hnf⟩ := hpre
    simp only [List.headD_cons] at hn hnu hntmp hnw hnf
    unfold NF Sp at hnf
    obtain ⟨⟨hsp1, hsp2⟩, hends⟩ := hnf
    simp only [normB, body, normBSpec]
    wp_steps
    wp_while B1 γ n
    case init =>
      wp_eval [B1]
      and_intros
      all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hv, hu, hw, htmp, hnv, hi0, hin, hji, hrun, hr1, hr0, hc⟩ hg
      wp_eval at hg hnv hi0 hin hji hrun hr1 hr0 hc hu hw htmp hv
      have hb : (l "i").toNat < (g.arrs "u").length := by rw [hu]; omega
      have hjlt : (l "j").toNat < (g.arrs "tmp").length := by rw [htmp]; omega
      have hj0 : 0 ≤ l "j" := by omega
      wp_step [hi0, hb]
      simp only [isWs]
      rw [hu]
      have hpt := hsp1 (l "i").toNat (by omega)
      wp_if h
      · have h32 : (γ.arrs "u")[(l "i").toNat]?.getD 0 = 32 := by
          rcases hpt with e | e
          · exact e
          · exact absurd (by unfold IsWs; omega) e
        try wp_steps
        wp_if hr
        · wp_steps [hj0, hjlt]
          wp_eval [B1]
          and_intros
          all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
          · simpa using h32
          · rw [show (l "i" + 1).toNat = (l "i").toNat + 1 by omega, hji]
            intro q hq
            rw [gs _ _ _ _ (by rw [← hji]; exact hjlt)]
            by_cases e : (l "i").toNat = q
            · rw [if_pos e, ← e, Nat.zero_add, h32]
            · rw [if_neg e]; exact hc q (by omega)
        · exfalso
          obtain ⟨hi1, hprev⟩ := hr1 (by omega)
          have := hsp2 (l "i" - 1).toNat (by omega) hprev
          rw [show (l "i" - 1).toNat + 1 = (l "i").toNat by omega] at this
          exact this h32
      · have hne : ¬ IsWs ((γ.arrs "u")[(l "i").toNat]?.getD 0) := by unfold IsWs; omega
        have hne32 : (γ.arrs "u")[(l "i").toNat]?.getD 0 ≠ 32 := fun e => hne (e ▸ ws32)
        wp_steps [hj0, hjlt]
        wp_eval [B1]
        and_intros
        all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
        · first | exact Or.inr hne32 | (right; simpa using hne32) | simpa using hne32
        · rw [show (l "i" + 1).toNat = (l "i").toNat + 1 by omega, hji]
          intro q hq
          rw [gs _ _ _ _ (by rw [← hji]; exact hjlt)]
          by_cases e : (l "i").toNat = q
          · rw [if_pos e, ← e, Nat.zero_add]
          · rw [if_neg e]; exact hc q (by omega)
    case exit =>
      rintro ⟨g, l⟩ ⟨hv, hu, hw, htmp, hnv, hi0, hin, hji, hrun, hr1, hr0, hc⟩ hg
      wp_eval at hg hnv hi0 hin hji hrun hr1 hr0 hc hu hw htmp hv
      wp_steps
      wp_while B2 γ n
      case init =>
        wp_eval [B2]
        and_intros
        all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
        · rwa [show n.toNat = (l "i").toNat by omega]
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨g, l⟩ ⟨hv, hu, hw, htmp, hnv, hjn, hc, ha, hd⟩ hg
        wp_eval at hg hnv hjn hc ha hd hu hw htmp hv
        have ha0 : 0 ≤ l "a" := by omega
        have hb : (l "a").toNat < (g.arrs "tmp").length := by rw [htmp]; omega
        wp_step [ha0, hb]
        simp only [isWs]
        have hfirst := (hends (by omega)).1
        have h0 := hc 0 (by omega)
        rw [Nat.zero_add] at h0
        rw [show (l "a").toNat = 0 by omega, h0]
        wp_if h
        · exfalso; exact hfirst (by unfold IsWs; omega)
        · wp_steps
          wp_eval [B2]
          and_intros
          all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
      case exit =>
        rintro ⟨g, l⟩ ⟨hv, hu, hw, htmp, hnv, hjn, hc, ha, hd⟩ hg
        wp_eval at hg hnv hjn hc ha hd hu hw htmp hv
        wp_steps
        wp_while B3 γ n
        case init =>
          wp_eval [B3]
          and_intros
          all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
        case guard => intro τ _; wp_eval
        case body =>
          rintro ⟨g, l⟩ ⟨hv, hu, hw, htmp, hnv, hjn, hc, ha, hbn, hd⟩ hg
          wp_eval at hg hnv hjn hc ha hbn hd hu hw htmp hv
          have hb0 : 0 ≤ l "b" - 1 := by omega
          have hb : (l "b" - 1).toNat < (g.arrs "tmp").length := by rw [htmp]; omega
          wp_step [hb0, hb]
          simp only [isWs]
          have hlast := (hends (by omega)).2
          have hl := hc (n.toNat - 1) (by omega)
          rw [Nat.zero_add] at hl
          rw [show (l "b" - 1).toNat = n.toNat - 1 by omega, hl]
          wp_if h
          · exfalso; exact hlast (by unfold IsWs; omega)
          · wp_steps
            wp_eval [B3]
            and_intros
            all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
        case exit =>
          rintro ⟨g, l⟩ ⟨hv, hu, hw, htmp, hnv, hjn, hc, ha, hbn, hd⟩ hg
          wp_eval at hg hnv hjn hc ha hbn hd hu hw htmp hv
          wp_steps
          wp_while B4 γ n
          case init =>
            wp_eval [B4]
            and_intros
            all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
          case guard => intro τ _; wp_eval
          case body =>
            rintro ⟨g, l⟩ ⟨hv, hu, hw, htmp, hnv, hc, ha, hbn, hk0, hkn, hcw⟩ hg
            wp_eval at hg hnv hc ha hbn hk0 hkn hcw hu hw htmp hv
            have hr0 : 0 ≤ l "a" + l "k" := by omega
            have hr : (l "a" + l "k").toNat < (g.arrs "tmp").length := by rw [htmp]; omega
            have hw0 : (l "k").toNat < (g.arrs "w").length := by rw [hw]; omega
            have hval : (g.arrs "tmp")[(l "a" + l "k").toNat]?.getD 0 =
                (γ.arrs "u")[(l "k").toNat]?.getD 0 := by
              have := hc (l "k").toNat (by omega)
              rw [Nat.zero_add] at this
              rw [show (l "a" + l "k").toNat = (l "k").toNat by omega, this]
            wp_steps [hr0, hr, hk0, hw0]
            wp_eval [B4]
            and_intros
            all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
            all_goals exact copied_set _ _ 0 _ _ _ (l "k").toNat _ hw0 hcw rfl (by omega) (by omega) hval
          case exit =>
            rintro ⟨g, l⟩ ⟨hv, hu, hw, htmp, hnv, hc, ha, hbn, hk0, hkn, hcw⟩ hg
            wp_eval at hg hnv hc ha hbn hk0 hkn hcw hu hw htmp hv
            wp_steps
            wp_eval
            and_intros
            all_goals first | rfl | omega | assumption | (rw [hu]; done) | (rw [hw]; done) | (intro hx; exfalso; omega) | (unfold IsWs; omega) | (intro q hq; omega) | skip
            all_goals (rw [show (l "b" - l "a").toNat = (l "k").toNat by omega]; exact hcw)

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_normA
  · split at hs
    · cases hs; subst_vars; exact body_normB
    · cases hs

/-! ## The theorem -/

theorem normalizeRuleText_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have ht := hlen "t"
  have htmp := hlen "tmp"
  have hu := hlen "u"
  have hw := hlen "w"
  simp [prog, findSize, evalExpr] at ht htmp hu hw
  simp only [spec] at hpre
  wp_eval at hpre
  have hti : ((contents ⟨"t"⟩).length : Int) = gv ⟨"n"⟩ := by rw [ht]; exact Int.toNat_of_nonneg hpre
  have htmpi : ((contents ⟨"tmp"⟩).length : Int) = gv ⟨"n"⟩ := by
    rw [htmp]; exact Int.toNat_of_nonneg hpre
  have hui : ((contents ⟨"u"⟩).length : Int) = gv ⟨"n"⟩ := by rw [hu]; exact Int.toNat_of_nonneg hpre
  have hwi : ((contents ⟨"w"⟩).length : Int) = gv ⟨"n"⟩ := by rw [hw]; exact Int.toNat_of_nonneg hpre
  simp only [main]
  wp_call
  case pre => wp_eval; omega
  case post =>
    intro v γ₁ ⟨hv0, hvn, hvars, hulen, htmplen, hw1, hnf⟩
    try wp_eval at hvn hvars hulen htmplen hw1
    try simp only [List.headD_cons] at hvn
    wp_steps
    wp_call
    case pre =>
      wp_eval
      and_intros
      all_goals first | omega | assumption | (rw [hw1]; omega) | skip
    case post =>
      intro v2 γ₂ ⟨hv2, hvars2, hu2, hcopy⟩
      try wp_eval at hv2 hvars2 hu2 hcopy
      try simp only [List.headD_cons] at hv2
      have hm1 : γ₂.vars "m1" = v := by
        first | (rw [hvars2]; wp_eval; done) | (simp [hvars2]; done) | (rw [hvars2]; simp)
      wp_steps
      simp only [spec]
      wp_eval
      try rw [hm1]
      refine ⟨by omega, by omega, fun k hk => ?_⟩
      have := hcopy k (by omega)
      simp only [Nat.zero_add] at this
      first
        | (rw [hu2]; exact this)
        | (simp only [List.getD_eq_getElem?_getD]; rw [hu2]; exact this)
        | (simp only [List.getD_eq_getElem?_getD, hu2] at this ⊢; exact this)

end Leadline.NormalizeRuleText
