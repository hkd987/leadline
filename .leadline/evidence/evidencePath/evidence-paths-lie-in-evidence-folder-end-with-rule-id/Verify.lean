/-
Leadline dogfood run: `evidencePath` in `packages/core/src/paths.ts` (copied
unchanged as `paths.ts`), against the rule "Evidence paths lie in the evidence
folder and end with the rule id" (pattern: bounds).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.EvidencePath

open LHL LHL.WP LHL.Interp

/-! ## Encoding

A string is a global array of its UTF-16 code units, with its length.

`evidencePath(symbol, ruleId)` is the template literal
`${EVIDENCE_DIR}/${symbolDir(symbol)}/${ruleId}` with `EVIDENCE_DIR` the constant
`.leadline/evidence`.  `symbolDir` is encoded as in the run for its own rule: the
loop reads the code unit `c = t[i]`; a unit in `[A-Za-z0-9._-]` is copied and `i`
moves by one; any other unit writes `_` (95), and `i` moves by two when `c` is a
high surrogate followed by a low one (one code point under the `u` flag), by one
otherwise.  It writes `sd` and returns its length.

The harness `main` is the body of `evidencePath` on the globals: the symbol `t`
(length `n`) and the rule id `r` (length `nr`).  It calls `symbolDir` (length
`s`), writes the 19 units of `.leadline/evidence/` to `p[0..19)`, copies
`sd[0..s)` to `p[19..19+s)`, writes `/` (47) at `p[19+s]`, copies `r[0..nr)` to
`p[20+s..)`, and stores the path's length `20 + s + nr` in `m`. -/

/-- The class `[A-Za-z0-9._-]`: the units `symbolDir` keeps. -/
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
  locals := ["s", "k"]
  body :=
    "s" ::= CALL "symbolDir" [G "n"] ;;
    A "p" 0 ::= 46 ;; A "p" 1 ::= 108 ;; A "p" 2 ::= 101 ;; A "p" 3 ::= 97 ;; A "p" 4 ::= 100 ;;
    A "p" 5 ::= 108 ;; A "p" 6 ::= 105 ;; A "p" 7 ::= 110 ;; A "p" 8 ::= 101 ;; A "p" 9 ::= 47 ;;
    A "p" 10 ::= 101 ;; A "p" 11 ::= 118 ;; A "p" 12 ::= 105 ;; A "p" 13 ::= 100 ;; A "p" 14 ::= 101 ;;
    A "p" 15 ::= 110 ;; A "p" 16 ::= 99 ;; A "p" 17 ::= 101 ;; A "p" 18 ::= 47 ;;
    "k" ::= 0 ;;
    WHILE (V "k" <? V "s") (A "p" (19 + V "k") ::= A "sd" (V "k") ;; "k" ::= V "k" + 1) ;;
    A "p" (19 + V "s") ::= 47 ;;
    "k" ::= 0 ;;
    WHILE (V "k" <? G "nr") (A "p" (20 + V "s" + V "k") ::= A "r" (V "k") ;; "k" ::= V "k" + 1) ;;
    G "m" ::= 20 + V "s" + G "nr"

def prog : Program where
  ints := ["n", "nr", "m"]
  arrays := [("t", G "n"), ("sd", G "n"), ("r", G "nr"), ("p", G "n" + G "nr" + 20)]
  procs := [("main", main), ("symbolDir", symbolDir)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Evidence paths lie in the evidence folder and end with the rule id".
`Assumes: the symbol is not ".."`; `Assumes: the rule id is lowercase ASCII
words joined by single hyphens`.

`pre`: `n ≥ 0` and every unit of the symbol is in `0..65535` (a string); the
symbol is not `..`; the rule id is `[a-z0-9]+(-[a-z0-9]+)*`.  `post`: the path
`p[0..m)` is `.leadline/evidence/`, then a folder name `d` of `ms = m - 20 - nr ≥ 0`
units, each in `[A-Za-z0-9._-]` (so no `/`), that is not `..`, then `/`, then
the rule id, whose units are neither `/` nor `.`.  The path's segments after
`.leadline/evidence` are `d` and the rule id: neither is `..` and neither holds
a `/`, so the path names a place inside the evidence folder, and it ends with
the rule id. -/

/-- `.leadline/evidence/`: `EVIDENCE_DIR` and the `/` after it. -/
def evidenceDir : List Int :=
  [46, 108, 101, 97, 100, 108, 105, 110, 101, 47, 101, 118, 105, 100, 101, 110, 99, 101, 47]

/-- The class `[A-Za-z0-9._-]`, as a proposition. -/
def Allowed (c : Int) : Prop :=
  (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 46 ∨ c = 95 ∨ c = 45

/-- `r[0..nr)` matches `^[a-z0-9]+(-[a-z0-9]+)*$`: lowercase ASCII words joined by
single hyphens. -/
def RuleId (r : List Int) (nr : Int) : Prop :=
  1 ≤ nr ∧
    (∀ k : Nat, k < nr.toNat →
      (97 ≤ r.getD k 0 ∧ r.getD k 0 ≤ 122) ∨ (48 ≤ r.getD k 0 ∧ r.getD k 0 ≤ 57) ∨ r.getD k 0 = 45) ∧
    r.getD 0 0 ≠ 45 ∧ r.getD (nr.toNat - 1) 0 ≠ 45 ∧
    ∀ k : Nat, k + 1 < nr.toNat → ¬ (r.getD k 0 = 45 ∧ r.getD (k + 1) 0 = 45)

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧
    (∀ k : Nat, k < (σ.arr "t").length → 0 ≤ (σ.arr "t").getD k 0 ∧ (σ.arr "t").getD k 0 ≤ 65535) ∧
    ¬ (σ.gv "n" = 2 ∧ (σ.arr "t").getD 0 0 = 46 ∧ (σ.arr "t").getD 1 0 = 46) ∧
    RuleId (σ.arr "r") (σ.gv "nr")
  post := fun _ e =>
    0 ≤ e.state.gv "m" - 20 - e.state.gv "nr" ∧
      (∀ k : Nat, k < 19 → (e.state.arr "p").getD k 0 = evidenceDir.getD k 0) ∧
      (∀ k : Nat, k < (e.state.gv "m" - 20 - e.state.gv "nr").toNat →
        Allowed ((e.state.arr "p").getD (19 + k) 0)) ∧
      ¬ (e.state.gv "m" - 20 - e.state.gv "nr" = 2 ∧
        (e.state.arr "p").getD 19 0 = 46 ∧ (e.state.arr "p").getD 20 0 = 46) ∧
      (e.state.arr "p").getD (19 + (e.state.gv "m" - 20 - e.state.gv "nr").toNat) 0 = 47 ∧
      ∀ k : Nat, k < (e.state.gv "nr").toNat →
        (e.state.arr "p").getD (20 + (e.state.gv "m" - 20 - e.state.gv "nr").toNat + k) 0 =
            (e.state.arr "r").getD k 0 ∧
          (e.state.arr "p").getD (20 + (e.state.gv "m" - 20 - e.state.gv "nr").toNat + k) 0 ≠ 47 ∧
          (e.state.arr "p").getD (20 + (e.state.gv "m" - 20 - e.state.gv "nr").toNat + k) 0 ≠ 46

/-! ## Checks against the tests

The rule's scenario: "calculateFee" and "fee-never-negative-never-exceeds-cap"
give ".leadline/evidence/calculateFee/fee-never-negative-never-exceeds-cap".
Also: a symbol with characters outside the class, and the empty symbol (an
empty folder name).  `post` accepts a scenario's result and rejects a path
through `..` and one whose rule id holds a `/`. -/

def codes (s : String) : List Int := s.toList.map (fun c => (c.toNat : Int))

def input (ts rs : List Int) : State :=
  mkEntry prog (vals [("n", ts.length), ("nr", rs.length)]) (arrs [("t", ts), ("r", rs)])

/-- `p[0..m)` after running `main` on `ts` and `rs`, or `none` on a fault. -/
def result (ts rs : List Int) : Option (List Int) :=
  match runMain prog 2000 (input ts rs) [] with
  | .done (.ok e, _) => some ((e.state.arr "p").take (e.state.gv "m").toNat)
  | _ => none

example : result (codes "calculateFee") (codes "fee-never-negative-never-exceeds-cap") =
    some (codes ".leadline/evidence/calculateFee/fee-never-negative-never-exceeds-cap") := by decide
example : result (codes "a(b") (codes "x-1") = some (codes ".leadline/evidence/a_b/x-1") := by decide
example : result [] (codes "r") = some (codes ".leadline/evidence//r") := by decide

def final (ts rs p : List Int) : State :=
  ((input ts rs).updGVar "m" p.length).updArr "p" p

example : spec.post (input [] []) (.ok (final (codes "a(b") (codes "x-1")
    (codes ".leadline/evidence/a_b/x-1"))) := by
  simp only [spec, Allowed]; decide
example : ¬ spec.post (input [] []) (.ok (final (codes "..") (codes "x")
    (codes ".leadline/evidence/../x"))) := by
  simp only [spec, Allowed]; decide
example : ¬ spec.post (input [] []) (.ok (final (codes "a") (codes "x/y")
    (codes ".leadline/evidence/a/x/y"))) := by
  simp only [spec, Allowed]; decide

/-! ## Proof

The contract of `symbolDir` (as in the run for its own rule, with
the frame of this program): it changes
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
    fun i v γ' => γ'.vars = i.1.vars ∧ γ'.arrs "t" = i.1.arrs "t" ∧ γ'.arrs "r" = i.1.arrs "r" ∧
      γ'.arrs "p" = i.1.arrs "p" ∧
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
  τ.glob.vars = γ.vars ∧ τ.arr "t" = γ.arrs "t" ∧ τ.arr "r" = γ.arrs "r" ∧ τ.arr "p" = γ.arrs "p" ∧
    (τ.arr "sd").length = (γ.arrs "sd").length ∧ τ.lv "n" = n ∧ 0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ τ.lv "i" ∧ τ.lv "i" ≤ n ∧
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
      rintro ⟨g, l⟩ ⟨hv, ht, hr, hp, hsd, hnv, hj0, hji, hin, hpos, hok, hsame⟩ hg
      wp_eval at hg hnv hj0 hji hin hpos hok hsame ht hr hp hsd hv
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
      rintro ⟨g, l⟩ ⟨hv, ht, hr, hp, hsd, hnv, hj0, hji, hin, hpos, hok, hsame⟩ hg
      wp_eval at hg hnv hj0 hji hin hpos hok hsame ht hr hp hsd hv
      have hin' : l "i" = n := by omega
      rw [hin'] at hsame hpos
      wp_steps
      wp_eval
      and_intros
      all_goals first | rfl | omega | assumption | skip

/-! ### The path -/

/-- `xs[0..q)` is `evidenceDir[0..q)`. -/
@[irreducible] def Head (xs : List Int) (q : Nat) : Prop :=
  ∀ k, k < q → xs[k]?.getD 0 = evidenceDir[k]?.getD 0

/-- `xs[off + q] = src[q]` below `k`. -/
def Copied (xs src : List Int) (off k : Nat) : Prop :=
  ∀ q, q < k → xs[off + q]?.getD 0 = src[q]?.getD 0

theorem head_zero (xs : List Int) : Head xs 0 := by
  unfold Head; intro k hk; omega

theorem head_step (xs : List Int) (q : Nat) (v : Int) (h : Head xs q) (hq : q < xs.length)
    (hv : evidenceDir[q]?.getD 0 = v) : Head (xs.set q v) (q + 1) := by
  unfold Head at h ⊢
  intro k hk
  rw [gs _ _ _ _ hq]
  by_cases e : q = k
  · rw [if_pos e, ← e, hv]
  · rw [if_neg e]; exact h k (by omega)

theorem head_set (xs : List Int) (i : Nat) (v : Int) (h : Head xs 19) (hi : 19 ≤ i)
    (hil : i < xs.length) : Head (xs.set i v) 19 := by
  unfold Head at h ⊢
  intro k hk
  rw [gs _ _ _ _ hil, if_neg (by omega)]; exact h k hk

theorem copied_push (xs src : List Int) (off k m i : Nat) (v : Int) (hi : i = off + k)
    (hk : i < xs.length) (h : Copied xs src off k) (hv : v = src[k]?.getD 0) (hm : m = k + 1) :
    Copied (xs.set i v) src off m := by
  subst hi hm hv
  intro q hq
  rw [gs _ _ _ _ hk]
  by_cases e : off + k = q + off ∨ k = q
  · have : k = q := by omega
    subst this; rw [if_pos rfl]
  · rw [if_neg (by omega)]; exact h q (by omega)

theorem copied_keep (xs src : List Int) (off k i : Nat) (v : Int) (h : Copied xs src off k)
    (hi : off + k ≤ i) (hil : i < xs.length) : Copied (xs.set i v) src off k := by
  intro q hq
  rw [gs _ _ _ _ hil, if_neg (by omega)]; exact h q hq

/-- The spec's `post`, on the final arrays and values. -/
def EvPost (p r : List Int) (m nr : Int) : Prop :=
  0 ≤ m - 20 - nr ∧
    (∀ k : Nat, k < 19 → p.getD k 0 = evidenceDir.getD k 0) ∧
    (∀ k : Nat, k < (m - 20 - nr).toNat → Allowed (p.getD (19 + k) 0)) ∧
    ¬ (m - 20 - nr = 2 ∧ p.getD 19 0 = 46 ∧ p.getD 20 0 = 46) ∧
    p.getD (19 + (m - 20 - nr).toNat) 0 = 47 ∧
    ∀ k : Nat, k < nr.toNat →
      p.getD (20 + (m - 20 - nr).toNat + k) 0 = r.getD k 0 ∧
        p.getD (20 + (m - 20 - nr).toNat + k) 0 ≠ 47 ∧ p.getD (20 + (m - 20 - nr).toNat + k) 0 ≠ 46

theorem spec_post (σ : State) (e : Exit) :
    spec.post σ e = EvPost (e.state.arr "p") (e.state.arr "r") (e.state.gv "m") (e.state.gv "nr") :=
  rfl

theorem evpost_of (p r sd t : List Int) (m nr s n nr0 : Int) (hm : m = 20 + s + nr)
    (hnr : nr = nr0) (hs0 : 0 ≤ s) (hhd : Head p 19) (hc1 : Copied p sd 19 s.toNat)
    (h47 : p[19 + s.toNat]?.getD 0 = 47) (hc2 : Copied p r (20 + s.toNat) nr0.toNat)
    (hok : Ok sd s.toNat) (hsame : Same sd t n s)
    (hdots : ¬ (n = 2 ∧ t[0]?.getD 0 = 46 ∧ t[1]?.getD 0 = 46))
    (hrch : ∀ k : Nat, k < nr0.toNat → (97 ≤ r[k]?.getD 0 ∧ r[k]?.getD 0 ≤ 122) ∨
      (48 ≤ r[k]?.getD 0 ∧ r[k]?.getD 0 ≤ 57) ∨ r[k]?.getD 0 = 45) :
    EvPost p r m nr := by
  subst hm hnr
  have hms : 20 + s + nr - 20 - nr = s := by omega
  unfold EvPost
  rw [hms]
  simp only [List.getD_eq_getElem?_getD]
  unfold Head at hhd
  unfold Ok at hok
  refine ⟨hs0, fun k hk => hhd k hk, fun k hk => ?_, ?_, h47, fun k hk => ?_⟩
  · rw [hc1 k hk]; exact hok k hk
  · rintro ⟨h2, h19, h20⟩
    have e0 := hc1 0 (by omega)
    have e1 := hc1 1 (by omega)
    unfold Same at hsame
    rcases hsame with ⟨hns, hcp⟩ | ⟨k, hk, h95⟩
    · apply hdots
      refine ⟨by omega, ?_, ?_⟩
      · rw [← hcp 0 (by omega), ← e0]; exact h19
      · rw [← hcp 1 (by omega), ← e1]; exact h20
    · have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · have : (19 : Nat) + 0 = 19 := rfl
        rw [this, h19] at e0; omega
      · have : (19 : Nat) + 1 = 20 := rfl
        rw [this, h20] at e1; omega
  · have e := hc2 k hk
    have := hrch k hk
    rw [e]
    refine ⟨rfl, by omega, by omega⟩

/-- The first copy: `sd[0..k)` to `p[19..19+k)`. -/
def L1 (γ : GlobalState) (s : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "sd" = γ.arrs "sd" ∧ τ.arr "r" = γ.arrs "r" ∧
    (τ.arr "p").length = (γ.arrs "p").length ∧ τ.lv "s" = s ∧ 0 ≤ τ.lv "k" ∧ τ.lv "k" ≤ s ∧
    Head (τ.arr "p") 19 ∧ Copied (τ.arr "p") (γ.arrs "sd") 19 (τ.lv "k").toNat

/-- The second copy: `r[0..k)` to `p[20+s..20+s+k)`, after the `/`. -/
def L2 (γ : GlobalState) (s nr : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ γ.vars "nr" = nr ∧ τ.arr "sd" = γ.arrs "sd" ∧ τ.arr "r" = γ.arrs "r" ∧
    (τ.arr "p").length = (γ.arrs "p").length ∧ τ.lv "s" = s ∧ 0 ≤ τ.lv "k" ∧ τ.lv "k" ≤ nr ∧
    Head (τ.arr "p") 19 ∧ Copied (τ.arr "p") (γ.arrs "sd") 19 s.toNat ∧
    (τ.arr "p")[19 + s.toNat]?.getD 0 = 47 ∧
    Copied (τ.arr "p") (γ.arrs "r") (20 + s.toNat) (τ.lv "k").toNat

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_symbolDir
  · cases hs

/-! ## The theorem -/

set_option maxHeartbeats 4000000 in
theorem evidencePath_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have ht := hlen "t"
  have hsd := hlen "sd"
  have hr := hlen "r"
  have hp := hlen "p"
  simp [prog, findSize, evalExpr, IntBinOp.apply] at ht hsd hr hp
  simp only [spec] at hpre
  obtain ⟨hn, -, hdots, hrid⟩ := hpre
  unfold RuleId at hrid
  wp_eval at hn hdots hrid
  obtain ⟨hnr1, hrch, -, -, -⟩ := hrid
  have hti : ((contents ⟨"t"⟩).length : Int) = gv ⟨"n"⟩ := by rw [ht]; exact Int.toNat_of_nonneg hn
  have hsdi : ((contents ⟨"sd"⟩).length : Int) = gv ⟨"n"⟩ := by
    rw [hsd]; exact Int.toNat_of_nonneg hn
  have hri : ((contents ⟨"r"⟩).length : Int) = gv ⟨"nr"⟩ := by
    rw [hr]; exact Int.toNat_of_nonneg (by omega)
  have hpi : ((contents ⟨"p"⟩).length : Int) = gv ⟨"n"⟩ + gv ⟨"nr"⟩ + 20 := by
    rw [hp]; exact Int.toNat_of_nonneg (by omega)
  simp only [main]
  wp_call
  case pre => wp_eval; omega
  case post =>
    intro s γ₁ ⟨hvars, ht1, hr1, hp1, hsd1, hs0, hsn, hpos, hok, hsame⟩
    try wp_eval at hvars ht1 hr1 hp1 hsd1 hsn hpos hok hsame
    try simp only [List.headD_cons] at hsn hpos hsame
    have hpl : 20 ≤ (γ₁.arrs "p").length := by rw [hp1]; omega
    have hnrv : γ₁.vars "nr" = gv ⟨"nr"⟩ := by rw [hvars]
    wp_steps [hpl]
    wp_while L1 γ₁ s
    case init =>
      wp_eval [L1]
      and_intros
      all_goals first | rfl | omega | assumption | skip
      · repeat (first
          | exact head_zero _
          | refine head_step _ _ _ ?_ (by first | omega | (simp only [List.length_set]; omega))
              (by decide))
      · intro q hq; omega
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hv, hsd', hr', hpl', hsv, hk0, hks, hhd, hcp⟩ hg
      wp_eval at hg hv hsd' hr' hpl' hsv hk0 hks hhd hcp
      have hb : (l "k").toNat < (g.arrs "sd").length := by rw [hsd', hsd1]; omega
      have hw0 : 0 ≤ 19 + l "k" := by omega
      have hw : (19 + l "k").toNat < (g.arrs "p").length := by rw [hpl', hp1]; omega
      wp_steps [hk0, hb, hw0, hw]
      wp_eval [L1]
      and_intros
      all_goals first | rfl | omega | assumption | skip
      · exact head_set _ _ _ hhd (by omega) hw
      · exact copied_push _ _ _ _ _ _ _ (by omega) hw hcp (by rw [hsd']) (by omega)
    case exit =>
      rintro ⟨g, l⟩ ⟨hv, hsd', hr', hpl', hsv, hk0, hks, hhd, hcp⟩ hg
      wp_eval at hg hv hsd' hr' hpl' hsv hk0 hks hhd hcp
      have hks' : (l "k").toNat = s.toNat := by omega
      rw [hks'] at hcp
      have h19s0 : 0 ≤ 19 + l "s" := by omega
      have h19s : (19 + l "s").toNat < (g.arrs "p").length := by rw [hpl', hp1]; omega
      wp_steps [h19s0, h19s]
      wp_while L2 γ₁ s (gv ⟨"nr"⟩)
      case init =>
        wp_eval [L2]
        and_intros
        all_goals first | rfl | omega | assumption | skip
        all_goals first
          | exact head_set _ _ _ hhd (by omega) h19s
          | exact copied_keep _ _ _ _ _ _ hcp (by omega) h19s
          | (rw [gs _ _ _ _ h19s, if_pos (by omega)])
          | (intro q hq; omega)
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨g, l⟩ ⟨hv, hnrg, hsd', hr', hpl', hsv, hk0, hknr, hhd, hcp1, h47, hcp2⟩ hg
        wp_eval at hg hv hnrg hsd' hr' hpl' hsv hk0 hknr hhd hcp1 h47 hcp2
        have hgnr : g.vars "nr" = gv ⟨"nr"⟩ := by rw [hv]; exact hnrg
        have hb : (l "k").toNat < (g.arrs "r").length := by rw [hr', hr1]; omega
        have hw0 : 0 ≤ 20 + l "s" + l "k" := by omega
        have hw : (20 + l "s" + l "k").toNat < (g.arrs "p").length := by rw [hpl', hp1]; omega
        wp_steps [hk0, hb, hw0, hw]
        wp_eval [L2]
        and_intros
        all_goals first | rfl | omega | assumption | skip
        all_goals first
          | exact head_set _ _ _ hhd (by omega) hw
          | exact copied_keep _ _ _ _ _ _ hcp1 (by omega) hw
          | (rw [gs _ _ _ _ hw, if_neg (by omega)]; exact h47)
          | exact copied_push _ _ _ _ _ _ _ (by omega) hw hcp2 (by rw [hr']) (by omega)
      case exit =>
        rintro ⟨g, l⟩ ⟨hv, hnrg, hsd', hr', hpl', hsv, hk0, hknr, hhd, hcp1, h47, hcp2⟩ hg
        wp_eval at hg hv hnrg hsd' hr' hpl' hsv hk0 hknr hhd hcp1 h47 hcp2
        have hgnr : g.vars "nr" = gv ⟨"nr"⟩ := by rw [hv]; exact hnrg
        have hkn : (l "k").toNat = (gv ⟨"nr"⟩).toNat := by omega
        rw [hkn, hr1] at hcp2
        wp_steps
        rw [spec_post]
        wp_eval
        rw [hr', hr1]
        exact evpost_of _ _ _ _ _ _ _ _ _ (by omega) hgnr hs0 hhd hcp1 h47 hcp2 hok hsame hdots hrch

end Leadline.EvidencePath
