/-
Leadline run: `unprovedExports` in `packages/core/src/lint.ts` (copied
unchanged as `lint.ts`), against the rule "An exported domain function is
reported exactly when the scope is exported and no rule proves it" (pattern:
total).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.UnprovedExports

open LHL LHL.WP LHL.Interp

/-! ## Encoding

`scope` is 0 for `'tagged'` and 1 for `'exported'`.  `mode` is read only for
each problem's severity, which the rule does not concern, so it is not
encoded.

The `n` domain functions are global arrays indexed by position: `ids[k]` is
the function's id and `exp[k]` its `exported` flag (1 true, 0 false).  An id
is a string used only as a key of `proved`, so each distinct string is a
distinct integer.  `file` and `line` go only into the problem's location,
which the rule does not concern, so they are not encoded.  `proved` is a set
of ids: the `m` integers `pr[0..m)`; `proved.has(id)` is the procedure `has`,
a scan of `pr` for `id`.

The returned list is the global array `out` with its length: `filter` keeps
function `k` and `map` turns it into one problem, so the encoding appends `k`
to `out` for each function kept, in order, and returns how many it appended.
`f.exported && !proved.has(f.id)` short-circuits as in the source: `has` runs
only for an exported function.  `if (scope === 'tagged') return []` returns
the empty list, length 0.  The harness `main` stores the length in `cnt`. -/

def has : Proc where
  params := ["id"]
  locals := ["j", "found"]
  body :=
    "j" ::= 0 ;; "found" ::= 0 ;;
    WHILE (V "j" <? G "m")
      (WHEN (A "pr" (V "j") ==? V "id") ("found" ::= 1) ;;
        "j" ::= V "j" + 1) ;;
    RETURN (V "found")

def unprovedExports : Proc where
  params := ["scope"]
  locals := ["k", "c", "id", "h"]
  body :=
    WHEN (V "scope" ==? 0) (RETURN 0) ;;
    "k" ::= 0 ;; "c" ::= 0 ;;
    WHILE (V "k" <? G "n")
      (WHEN (A "exp" (V "k") ==? 1)
        ("id" ::= A "ids" (V "k") ;;
          "h" ::= CALL "has" [V "id"] ;;
          WHEN (V "h" ==? 0) (A "out" (V "c") ::= V "k" ;; "c" ::= V "c" + 1)) ;;
        "k" ::= V "k" + 1) ;;
    RETURN (V "c")

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "unprovedExports" [G "scope"] ;;
    G "cnt" ::= V "t"

def prog : Program where
  ints := ["n", "m", "scope", "cnt"]
  arrays := [("ids", G "n"), ("exp", G "n"), ("pr", G "m"), ("out", G "n")]
  procs := [("main", main), ("unprovedExports", unprovedExports), ("has", has)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "An exported domain function is reported exactly when the scope is
exported and no rule proves it".  `Assumes: function ids are compared as
opaque strings`.

`pre`: `n, m ≥ 0`; `scope` is 0 or 1 and each `exported` flag is 0 or 1 (the
`Scope` type and `boolean`); ids are any integers.  `post`: the list has
`cnt ≥ 0` problems; they name functions `0 ≤ out[q] < n` in strictly
increasing order, so each function is reported at most once and in the order
given; and function `k` is reported exactly when the scope is `'exported'`,
`k` is exported and no id in `proved` equals its id. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧ 0 ≤ σ.gv "m" ∧ (σ.gv "scope" = 0 ∨ σ.gv "scope" = 1) ∧
    ∀ k : Nat, k < (σ.gv "n").toNat → (σ.arr "exp").getD k 0 = 0 ∨ (σ.arr "exp").getD k 0 = 1
  post := fun σ e =>
    0 ≤ e.state.gv "cnt" ∧
    (∀ q : Nat, q < (e.state.gv "cnt").toNat → ∀ p : Nat, p < q →
      (e.state.arr "out").getD p 0 < (e.state.arr "out").getD q 0) ∧
    (∀ q : Nat, q < (e.state.gv "cnt").toNat →
      0 ≤ (e.state.arr "out").getD q 0 ∧ (e.state.arr "out").getD q 0 < σ.gv "n") ∧
    ∀ k : Nat, k < (σ.gv "n").toNat →
      ((∃ q : Nat, q < (e.state.gv "cnt").toNat ∧ (e.state.arr "out").getD q 0 = (k : Int)) ↔
        (σ.gv "scope" = 1 ∧ (σ.arr "exp").getD k 0 = 1 ∧
          ∀ j : Nat, j < (σ.gv "m").toNat → (σ.arr "pr").getD j 0 ≠ (σ.arr "ids").getD k 0))

/-! ## Checks against the tests

The rule's scenario: the exported functions `fee#calculateFee` (id 1) and
`fee#splitEvenly` (id 2) and the private `fee#helper` (id 3), with a rule
proving `fee#calculateFee`: with the scope `exported` only function 1
(`fee#splitEvenly`) is reported, and with `tagged` nothing is.  Also: two
functions sharing an id, an id in `proved` that names no function, and no
functions at all.  `post` accepts the scenario's result and rejects a result
that also reports the proved function, or that reports anything under
`tagged`. -/

def input (scope : Int) (ids exp pr : List Int) : State :=
  mkEntry prog (vals [("n", ids.length), ("m", pr.length), ("scope", scope)])
    (arrs [("ids", ids), ("exp", exp), ("pr", pr)])

/-- `out[0..cnt)` after running `main`, or `none` on a fault. -/
def result (scope : Int) (ids exp pr : List Int) : Option (List Int) :=
  match runMain prog 500 (input scope ids exp pr) [] with
  | .done (.ok e, _) => some ((e.state.arr "out").take (e.state.gv "cnt").toNat)
  | _ => none

example : result 1 [1, 2, 3] [1, 1, 0] [1] = some [1] := by decide
example : result 0 [1, 2, 3] [1, 1, 0] [1] = some [] := by decide
example : result 1 [5, 5, 7, 8] [1, 0, 1, 1] [8, 9] = some [0, 2] := by decide
example : result 1 [] [] [4] = some [] := by decide

def final (scope : Int) (ids exp pr out : List Int) : State :=
  ((input scope ids exp pr).updGVar "cnt" out.length).updArr "out"
    (out ++ List.replicate (ids.length - out.length) 0)

example : spec.post (input 1 [1, 2, 3] [1, 1, 0] [1]) (.ok (final 1 [1, 2, 3] [1, 1, 0] [1] [1])) := by
  simp only [spec]; decide
example : ¬ spec.post (input 1 [1, 2, 3] [1, 1, 0] [1])
    (.ok (final 1 [1, 2, 3] [1, 1, 0] [1] [0, 1])) := by
  simp only [spec]; decide
example : ¬ spec.post (input 0 [1, 2, 3] [1, 1, 0] [1]) (.ok (final 0 [1, 2, 3] [1, 1, 0] [1] [1])) := by
  simp only [spec]; decide

/-! ## Proof -/

/-- Some position of `xs[0..c)` holds `k`. -/
def Mem (xs : List Int) (c : Nat) (k : Int) : Prop := ∃ q : Nat, q < c ∧ xs[q]?.getD 0 = k

/-- `xs[0..c)` is strictly increasing. -/
def Inc (xs : List Int) (c : Nat) : Prop :=
  ∀ q : Nat, q < c → ∀ p : Nat, p < q → xs[p]?.getD 0 < xs[q]?.getD 0

/-- Every entry of `xs[0..c)` lies in `[0, k)`. -/
def Below (xs : List Int) (c : Nat) (k : Int) : Prop :=
  ∀ q : Nat, q < c → 0 ≤ xs[q]?.getD 0 ∧ xs[q]?.getD 0 < k

/-- Function `k` is exported and no id in `pr[0..m)` is its id. -/
def Cond (γ : GlobalState) (k : Nat) : Prop :=
  (γ.arrs "exp")[k]?.getD 0 = 1 ∧
    ∀ j : Nat, j < (γ.vars "m").toNat → (γ.arrs "pr")[j]?.getD 0 ≠ (γ.arrs "ids")[k]?.getD 0

/-- What the call returns, `out[0..c)`, given the globals `γ` and the scope. -/
def Result (γ : GlobalState) (scope : Int) (out : List Int) (c : Int) : Prop :=
  0 ≤ c ∧ Inc out c.toNat ∧ Below out c.toNat (γ.vars "n") ∧
    ∀ k : Nat, k < (γ.vars "n").toNat → (Mem out c.toNat k ↔ scope = 1 ∧ Cond γ k)

/-- After the first `k` functions: `out[0..c)` lists, in order, those that are reported. -/
@[irreducible] def Acc (γ : GlobalState) (out : List Int) (c k : Int) : Prop :=
  Inc out c.toNat ∧ Below out c.toNat k ∧
    ∀ k' : Nat, k' < k.toNat → (Mem out c.toNat k' ↔ Cond γ k')

/-- `found` says whether `id` is among `pr[0..j)`. -/
@[irreducible] def Found (pr : List Int) (id j f : Int) : Prop :=
  (f = 0 ∨ f = 1) ∧ (f = 1 ↔ ∃ q : Nat, q < j.toNat ∧ pr[q]?.getD 0 = id)

theorem gs (l : List Int) (i k : Nat) (v : Int) (hi : i < l.length) :
    (l.set i v)[k]?.getD 0 = if i = k then v else l[k]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : i = k
  · subst h; simp [hi]
  · simp [h]

theorem mem_push (xs : List Int) (c : Nat) (v w : Int) (hc : c < xs.length) :
    Mem (xs.set c v) (c + 1) w ↔ Mem xs c w ∨ v = w := by
  unfold Mem
  constructor
  · rintro ⟨q, hq, hv⟩
    rw [gs _ _ _ _ hc] at hv
    by_cases e : c = q
    · rw [if_pos e] at hv; exact Or.inr hv
    · rw [if_neg e] at hv; exact Or.inl ⟨q, by omega, hv⟩
  · rintro (⟨q, hq, hv⟩ | hv)
    · refine ⟨q, by omega, ?_⟩
      rw [gs _ _ _ _ hc, if_neg (by omega)]; exact hv
    · refine ⟨c, by omega, ?_⟩
      rw [gs _ _ _ _ hc, if_pos rfl]; exact hv

theorem inc_push (xs : List Int) (c : Nat) (k : Int) (hc : c < xs.length)
    (hi : Inc xs c) (hb : Below xs c k) : Inc (xs.set c k) (c + 1) := by
  intro q hq p hp
  rw [gs _ _ _ _ hc, gs _ _ _ _ hc, if_neg (show ¬ c = p by omega)]
  by_cases e : c = q
  · rw [if_pos e]; exact (hb p (by omega)).2
  · rw [if_neg e]; exact hi q (by omega) p hp

theorem below_push (xs : List Int) (c : Nat) (k : Int) (hc : c < xs.length) (hk : 0 ≤ k)
    (hb : Below xs c k) : Below (xs.set c k) (c + 1) (k + 1) := by
  intro q hq
  rw [gs _ _ _ _ hc]
  by_cases e : c = q
  · rw [if_pos e]; omega
  · rw [if_neg e]; have := hb q (by omega); omega

theorem acc_init (γ : GlobalState) (out : List Int) : Acc γ out 0 0 := by
  unfold Acc
  exact ⟨fun q hq => by simp at hq, fun q hq => by simp at hq, fun k hk => by simp at hk⟩

theorem acc_report (γ : GlobalState) (out : List Int) (c k : Int) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hlen : c.toNat < out.length) (ha : Acc γ out c k) (hcond : Cond γ k.toNat) :
    Acc γ (out.set c.toNat k) (c + 1) (k + 1) := by
  unfold Acc at ha ⊢
  obtain ⟨hinc, hb, hm⟩ := ha
  rw [show (c + 1).toNat = c.toNat + 1 by omega, show (k + 1).toNat = k.toNat + 1 by omega]
  refine ⟨inc_push _ _ _ hlen hinc hb, below_push _ _ _ hlen hk hb, fun k' hk' => ?_⟩
  rw [mem_push _ _ _ _ hlen]
  by_cases e : k' = k.toNat
  · subst e
    exact ⟨fun _ => hcond, fun _ => Or.inr (by omega)⟩
  · rw [← hm k' (by omega)]
    exact ⟨fun h => h.elim id (fun h' => absurd h' (by omega)), Or.inl⟩

theorem acc_skip (γ : GlobalState) (out : List Int) (c k : Int) (hk : 0 ≤ k)
    (ha : Acc γ out c k) (hcond : ¬ Cond γ k.toNat) : Acc γ out c (k + 1) := by
  unfold Acc at ha ⊢
  obtain ⟨hinc, hb, hm⟩ := ha
  rw [show (k + 1).toNat = k.toNat + 1 by omega]
  refine ⟨hinc, fun q hq => by have := hb q hq; omega, fun k' hk' => ?_⟩
  by_cases e : k' = k.toNat
  · subst e
    refine ⟨fun ⟨q, hq, hv⟩ => ?_, fun h => absurd h hcond⟩
    have := hb q hq; omega
  · exact hm k' (by omega)

theorem result_of_acc (γ : GlobalState) (out : List Int) (c : Int) (hc : 0 ≤ c)
    (ha : Acc γ out c (γ.vars "n")) : Result γ 1 out c := by
  unfold Acc at ha
  obtain ⟨hinc, hb, hm⟩ := ha
  unfold Result
  exact ⟨hc, hinc, hb, fun k hk => by rw [hm k hk]; simp⟩

theorem result_tagged (γ : GlobalState) (out : List Int) : Result γ 0 out 0 := by
  unfold Result
  refine ⟨Int.le_refl _, fun q hq => by simp at hq, fun q hq => by simp at hq, fun k _ => ?_⟩
  constructor
  · rintro ⟨q, hq, _⟩; simp at hq
  · rintro ⟨h, _⟩; omega

theorem found_init (pr : List Int) (id : Int) : Found pr id 0 0 := by
  unfold Found
  exact ⟨Or.inl rfl, ⟨fun h => by omega, fun ⟨q, hq, _⟩ => by simp at hq⟩⟩

theorem found_hit (pr : List Int) (id j : Int) (hj : 0 ≤ j)
    (h : pr[j.toNat]?.getD 0 = id) : Found pr id (j + 1) 1 := by
  unfold Found
  exact ⟨Or.inr rfl, ⟨fun _ => ⟨j.toNat, by omega, h⟩, fun _ => rfl⟩⟩

theorem found_miss (pr : List Int) (id j f : Int) (hj : 0 ≤ j)
    (h : ¬ pr[j.toNat]?.getD 0 = id) (hf : Found pr id j f) : Found pr id (j + 1) f := by
  unfold Found at hf ⊢
  obtain ⟨h01, hiff⟩ := hf
  refine ⟨h01, ?_⟩
  rw [hiff]
  constructor
  · rintro ⟨q, hq, hv⟩; exact ⟨q, by omega, hv⟩
  · rintro ⟨q, hq, hv⟩
    by_cases e : q = j.toNat
    · subst e; exact absurd hv h
    · exact ⟨q, by omega, hv⟩

def hasSpec : Contract :=
  .returning (fun i => 0 ≤ i.1.vars "m" ∧ (i.1.vars "m").toNat ≤ (i.1.arrs "pr").length)
    fun i v γ' => γ' = i.1 ∧ Found (i.1.arrs "pr") (i.2.headD 0) (i.1.vars "m") v

def uSpec : Contract :=
  .returning
    (fun i => (i.2.headD 0 = 0 ∨ i.2.headD 0 = 1) ∧ 0 ≤ i.1.vars "n" ∧ 0 ≤ i.1.vars "m" ∧
      (i.1.arrs "ids").length = (i.1.vars "n").toNat ∧
      (i.1.arrs "exp").length = (i.1.vars "n").toNat ∧
      (i.1.arrs "pr").length = (i.1.vars "m").toNat ∧
      (i.1.arrs "out").length = (i.1.vars "n").toNat)
    fun i v γ' => γ'.vars = i.1.vars ∧ γ'.arrs "ids" = i.1.arrs "ids" ∧
      γ'.arrs "exp" = i.1.arrs "exp" ∧ γ'.arrs "pr" = i.1.arrs "pr" ∧
      Result i.1 (i.2.headD 0) (γ'.arrs "out") v

def specs : List (PName × Contract) := [("unprovedExports", uSpec), ("has", hasSpec)]

/-- The scan of `pr`: `found` says whether `id` is among `pr[0..j)`. -/
def invHas (γ : GlobalState) (id : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "id" = id ∧ 0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ γ.vars "m" ∧
    Found (γ.arrs "pr") id (τ.lv "j") (τ.lv "found")

theorem body_has : ProcWp (specContracts prog.table specs) hasSpec prog.table "has" := by
  refine ⟨has, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [id], _ =>
    obtain ⟨hm, hpr⟩ := hpre
    dsimp only at hm hpr
    simp only [has, hasSpec, List.headD_cons]
    wp_steps
    wp_while invHas γ id
    case init =>
      simp only [invHas]; wp_eval
      exact ⟨hm, found_init _ _⟩
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨γ', l⟩ ⟨hgl, hid, hj0, hjm, hf⟩ hg
      obtain rfl : γ = γ' := hgl.symm
      wp_eval at hg hid hj0 hjm
      have hb : (l "j").toNat < (γ.arrs "pr").length := by omega
      wp_if h
      · wp_steps
        wp_eval [invHas]
        refine ⟨hid, by omega, by omega, ?_⟩
        exact found_hit _ _ _ hj0 (by rw [← hid]; exact h.2)
      · wp_steps
        wp_eval [invHas]
        refine ⟨hid, by omega, by omega, ?_⟩
        exact found_miss _ _ _ _ hj0 (by rw [← hid]; exact h.2) hf
      · omega
    case exit =>
      rintro ⟨γ', l⟩ ⟨hgl, hid, hj0, hjm, hf⟩ hg
      obtain rfl : γ = γ' := hgl.symm
      wp_eval at hg hid hj0 hjm
      wp_steps
      try simp only [onOk, Contract.returning]
      wp_eval
      change Found _ _ (l "j") (l "found") at hf
      rw [show l "j" = γ.vars "m" by omega] at hf
      exact hf

/-- The main loop: functions `0..k` done, frames on the globals. -/
def invU (γ : GlobalState) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.glob.arrs "ids" = γ.arrs "ids" ∧ τ.glob.arrs "exp" = γ.arrs "exp" ∧
    τ.glob.arrs "pr" = γ.arrs "pr" ∧ (τ.glob.arrs "out").length = (γ.arrs "out").length ∧
    τ.lv "scope" = 1 ∧ 0 ≤ τ.lv "c" ∧ τ.lv "c" ≤ τ.lv "k" ∧ τ.lv "k" ≤ γ.vars "n" ∧
    Acc γ (τ.glob.arrs "out") (τ.lv "c") (τ.lv "k")

set_option maxHeartbeats 1000000 in
theorem body_unprovedExports :
    ProcWp (specContracts prog.table specs) uSpec prog.table "unprovedExports" := by
  refine ⟨unprovedExports, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [sc], _ =>
    obtain ⟨hsc, hn, hm, hids, hexp, hpr, hout⟩ := hpre
    dsimp only at hsc hn hm hids hexp hpr hout
    simp only [List.headD_cons] at hsc
    simp only [unprovedExports, uSpec, List.headD_cons]
    wp_if h
    · refine WpD.seq (fun _ => False) ?_ (fun _ h => h.elim)
      refine WpD.retv rfl ?_
      try simp only [onOk, Contract.returning]
      try wp_eval
      try wp_eval at h
      rw [h]
      exact result_tagged _ _
    · try wp_eval at h
      wp_steps
      wp_while invU γ
      case init =>
        simp only [invU]; wp_eval
        exact ⟨by omega, by omega, acc_init _ _⟩
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨g, l⟩ ⟨hv, hi, he, hp, ho, hs, hc0, hck, hkn, hacc⟩ hg
        wp_eval at hg hv hi he hp ho hs hc0 hck hkn
        have hgn : g.vars "n" = γ.vars "n" := by rw [hv]
        have hgm : g.vars "m" = γ.vars "m" := by rw [hv]
        have hbe : (l "k").toNat < (g.arrs "exp").length := by rw [he]; omega
        have hbi : (l "k").toNat < (g.arrs "ids").length := by rw [hi]; omega
        have hbo : (l "c").toNat < (g.arrs "out").length := by rw [ho]; omega
        wp_if h1
        · wp_steps [hbi]
          wp_call
          case pre => wp_eval; rw [hgm, hp]; omega
          case post =>
            intro v g2 ⟨hg2, hfound⟩
            subst hg2
            try simp only [List.headD_cons] at hfound
            unfold Found at hfound
            obtain ⟨hv01, hviff⟩ := hfound
            try simp only [State.updLocal] at hviff
            rw [hgm, hp, hi] at hviff
            wp_if h2
            · wp_steps [hbo]
              wp_eval [invU]
              refine ⟨hv, hi, he, hp, by first | exact ho | (rw [List.length_set]; exact ho), hs,
                by omega, by omega, by omega, ?_⟩
              refine acc_report _ _ _ _ hc0 (by omega) hbo hacc ⟨by rw [← he]; exact h1.2, ?_⟩
              intro j hj heq
              have := hviff.mpr ⟨j, hj, heq⟩
              omega
            · wp_steps
              wp_eval [invU]
              refine ⟨hv, hi, he, hp, ho, hs, hc0, by omega, by omega, ?_⟩
              refine acc_skip _ _ _ _ (by omega) hacc ?_
              rintro ⟨_, hnone⟩
              obtain ⟨j, hj, heq⟩ := hviff.mp (by omega)
              exact hnone j hj heq
        · wp_steps
          wp_eval [invU]
          refine ⟨hv, hi, he, hp, ho, hs, hc0, by omega, by omega, ?_⟩
          refine acc_skip _ _ _ _ (by omega) hacc ?_
          rintro ⟨hx, _⟩
          rw [he] at h1
          exact h1.2 hx
        · omega
      case exit =>
        rintro ⟨g, l⟩ ⟨hv, hi, he, hp, ho, hs, hc0, hck, hkn, hacc⟩ hg
        wp_eval at hg hv hi he hp ho hs hc0 hck hkn
        have hgn : g.vars "n" = γ.vars "n" := by rw [hv]
        wp_steps
        try simp only [onOk, Contract.returning]
        wp_eval
        change Acc γ (g.arrs "out") (l "c") (l "k") at hacc
        rw [show l "k" = γ.vars "n" by omega] at hacc
        have hsc1 : sc = 1 := by omega
        rw [hsc1]
        exact ⟨hv, hi, he, hp, result_of_acc _ _ _ hc0 hacc⟩

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_unprovedExports
  · split at hs
    · cases hs; subst_vars; exact body_has
    · cases hs

/-! ## The theorem -/

theorem unprovedExports_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hids := hlen "ids"
  have hexp := hlen "exp"
  have hpr := hlen "pr"
  have hout := hlen "out"
  simp [prog, findSize, evalExpr] at hids hexp hpr hout
  simp only [spec] at hpre
  obtain ⟨hn, hm, hsc, _⟩ := hpre
  wp_eval at hn hm hsc
  simp only [main]
  wp_call
  case pre => wp_eval; exact ⟨hsc, hn, hm, hids, hexp, hpr, hout⟩
  case post =>
    intro v γ₁ ⟨hv, hi, he, hp, hres⟩
    wp_steps
    simp only [spec]
    wp_eval
    unfold Result Inc Below Mem Cond at hres
    simp only [List.headD_cons] at hres
    exact hres

end Leadline.UnprovedExports
