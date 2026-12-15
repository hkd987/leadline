/-
Leadline run: `matchSymbol` in `packages/core/src/symbols.ts` (copied unchanged
as `symbols.ts`), against the rule "A reference resolves only when exactly one
declaration matches it" (pattern: total).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.MatchSymbol

open LHL LHL.WP LHL.Interp

/-! ## Encoding

Strings are compared only with `===` (`Assumes: declaration paths and
parameter types are compared as opaque strings`), so each distinct string is
an integer code, and `===` is `==?` on codes.

The `nd` declarations are global arrays in the shape of a table of slices:
declaration `d`'s `qualifiedPath` is `dp[doff[d]..doff[d+1])` and its
`parameterTypes` is `dt[toff[d]..toff[d+1])`.  The reference's `path` is `rp`
(length `rn`); `hasSig` is 1 when `signature` is defined, and the signature is
`rs` (length `sn`).  A declaration is its index `d`.

`endsWith(full, suffix)` is the procedure `ends d`: it returns 0 when the
reference is longer than the path, and otherwise compares
`full[offset + i]`, which is `dp[doff[d] + (len - rn) + i] = dp[doff[d+1] - rn + i]`,
with `rp[i]` for `i` from 0, stopping at the first difference as `every`
does.  `sameSignature(a, b)` is `same d`: lengths first, then `rs[i]` with
`dt[toff[d] + i]`.

`declarations.filter(...)` is the loop of `main` over `i`: `same` is called
only when `ends` gave 1 and the signature is defined, as `&&` and `||` do.
The array `matches` is kept as its length `cnt` and its first element
`first`, which are all the function reads of it: `only` is `matches[0]`,
`undefined` exactly when `cnt = 0` (a declaration is an object, never
`undefined`).  The result is the global `kind`: 0 for `err({ kind: 'none' })`,
2 for `err({ kind: 'ambiguous', ... })`, 1 for `ok(only)` with `res` the
index of `only`.  The candidate ids are not encoded: the rule does not read
them. -/

def ends : Proc where
  params := ["d"]
  locals := ["lo", "hi", "k", "ok"]
  body :=
    "lo" ::= A "doff" (V "d") ;; "hi" ::= A "doff" (V "d" + 1) ;;
    IF (G "rn" >? V "hi" - V "lo") (RETURN 0)
      ("k" ::= 0 ;; "ok" ::= 1 ;;
        WHILE (V "k" <? G "rn" &&? V "ok" ==? 1)
          (IF (A "dp" (V "hi" - G "rn" + V "k") ==? A "rp" (V "k"))
            ("k" ::= V "k" + 1) ("ok" ::= 0)) ;;
        RETURN (V "ok"))

def same : Proc where
  params := ["d"]
  locals := ["lo", "hi", "k", "ok"]
  body :=
    "lo" ::= A "toff" (V "d") ;; "hi" ::= A "toff" (V "d" + 1) ;;
    IF (G "sn" !=? V "hi" - V "lo") (RETURN 0)
      ("k" ::= 0 ;; "ok" ::= 1 ;;
        WHILE (V "k" <? G "sn" &&? V "ok" ==? 1)
          (IF (A "rs" (V "k") ==? A "dt" (V "lo" + V "k"))
            ("k" ::= V "k" + 1) ("ok" ::= 0)) ;;
        RETURN (V "ok"))

def main : Proc where
  params := []
  locals := ["i", "e", "s", "cnt", "first"]
  body :=
    "i" ::= 0 ;; "cnt" ::= 0 ;; "first" ::= 0 ;;
    WHILE (V "i" <? G "nd")
      ("e" ::= CALL "ends" [V "i"] ;;
        WHEN (V "e" ==? 1 &&? G "hasSig" ==? 1) ("s" ::= CALL "same" [V "i"] ;; "e" ::= V "s") ;;
        WHEN (V "e" ==? 1) (WHEN (V "cnt" ==? 0) ("first" ::= V "i") ;; "cnt" ::= V "cnt" + 1) ;;
        "i" ::= V "i" + 1) ;;
    IF (V "cnt" ==? 0) (G "kind" ::= 0)
      (IF (V "cnt" >? 1) (G "kind" ::= 2) (G "kind" ::= 1 ;; G "res" ::= V "first"))

def prog : Program where
  ints := ["nd", "pn", "tn", "rn", "hasSig", "sn", "kind", "res"]
  arrays := [("doff", G "nd" + 1), ("dp", G "pn"), ("toff", G "nd" + 1), ("dt", G "tn"),
    ("rp", G "rn"), ("rs", G "sn")]
  procs := [("main", main), ("ends", ends), ("same", same)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "A reference resolves only when exactly one declaration matches it".
`Assumes: declaration paths and parameter types are compared as opaque strings`.

A declaration `d` matches the reference when its path ends with the
reference's path, string for string (`Ends`), and, when the reference has a
signature, its parameter types are that signature, string for string
(`Same`).

`pre`: the counts are at least 0 and every declaration's two slices lie
inside `dp` and `dt` (the encoding of the arrays of strings).  `post`: the
result is `ok` with a matching declaration exactly when it is the only one
that matches; `none` exactly when none matches; `ambiguous` exactly when two
different declarations match. -/

/-- Declaration `d`'s path ends with the reference's path. -/
def Ends (γ : GlobalState) (d : Nat) : Prop :=
  γ.vars "rn" ≤ (γ.arrs "doff")[d + 1]?.getD 0 - (γ.arrs "doff")[d]?.getD 0 ∧
    ∀ k : Nat, k < (γ.vars "rn").toNat →
      (γ.arrs "dp")[((γ.arrs "doff")[d + 1]?.getD 0 - γ.vars "rn" + k).toNat]?.getD 0 =
        (γ.arrs "rp")[k]?.getD 0

/-- Declaration `d`'s parameter types are the reference's signature. -/
def Same (γ : GlobalState) (d : Nat) : Prop :=
  γ.vars "sn" = (γ.arrs "toff")[d + 1]?.getD 0 - (γ.arrs "toff")[d]?.getD 0 ∧
    ∀ k : Nat, k < (γ.vars "sn").toNat →
      (γ.arrs "rs")[k]?.getD 0 = (γ.arrs "dt")[((γ.arrs "toff")[d]?.getD 0 + k).toNat]?.getD 0

/-- Declaration `d` matches the reference. -/
def Matches (γ : GlobalState) (d : Nat) : Prop :=
  Ends γ d ∧ (γ.vars "hasSig" = 1 → Same γ d)

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "nd" ∧ 0 ≤ σ.gv "rn" ∧ 0 ≤ σ.gv "sn" ∧
    ∀ d : Nat, d < (σ.gv "nd").toNat →
      0 ≤ (σ.arr "doff").getD d 0 ∧ (σ.arr "doff").getD d 0 ≤ (σ.arr "doff").getD (d + 1) 0 ∧
      (σ.arr "doff").getD (d + 1) 0 ≤ σ.gv "pn" ∧
      0 ≤ (σ.arr "toff").getD d 0 ∧ (σ.arr "toff").getD d 0 ≤ (σ.arr "toff").getD (d + 1) 0 ∧
      (σ.arr "toff").getD (d + 1) 0 ≤ σ.gv "tn"
  post := fun σ e =>
    (e.state.gv "kind" = 1 ∧ 0 ≤ e.state.gv "res" ∧ e.state.gv "res" < σ.gv "nd" ∧
      Matches σ.glob (e.state.gv "res").toNat ∧
      ∀ d : Nat, d < (σ.gv "nd").toNat → Matches σ.glob d → d = (e.state.gv "res").toNat) ∨
    (e.state.gv "kind" = 0 ∧ ∀ d : Nat, d < (σ.gv "nd").toNat → ¬ Matches σ.glob d) ∨
    (e.state.gv "kind" = 2 ∧ ∃ d₂ : Nat, d₂ < (σ.gv "nd").toNat ∧
      ∃ d₁ : Nat, d₁ < d₂ ∧ Matches σ.glob d₁ ∧ Matches σ.glob d₂)

/-! ## Checks against the tests

The rule's scenario: the declarations `Fees.lateFee(int)` and
`Fees.lateFee(int,int)` (codes: `Fees` 1, `lateFee` 2, `int` 3, `fee` 4).
`lateFee` is ambiguous, `lateFee(int)` resolves to the first, `fee` matches
nothing.  Also: `Fees.lateFee(int,int)` resolves to the second, a reference
longer than every path and an empty declaration list match nothing, and an
empty signature matches only a declaration without parameters.  `post`
accepts the scenario's results and rejects `ok` for an ambiguous reference. -/

def offsets (ls : List (List Int)) : List Int :=
  (((ls.map List.length).scanl (fun a b => a + b) (0 : Nat)).map (fun x : Nat => (x : Int)))

/-- Declarations as (path, parameter types); the reference as a path and an optional signature. -/
def input (ds : List (List Int × List Int)) (rp : List Int) (sig : Option (List Int)) : State :=
  let ps := ds.map (·.1)
  let ts := ds.map (·.2)
  let rs := sig.getD []
  mkEntry prog
    (vals [("nd", ds.length), ("pn", ps.flatten.length), ("tn", ts.flatten.length),
      ("rn", rp.length), ("hasSig", if sig.isSome then 1 else 0), ("sn", rs.length)])
    (arrs [("doff", offsets ps), ("dp", ps.flatten), ("toff", offsets ts), ("dt", ts.flatten),
      ("rp", rp), ("rs", rs)])

/-- `(kind, res)` after running `main`, `res` only for `ok` (else -1), or `none` on a fault. -/
def result (ds : List (List Int × List Int)) (rp : List Int) (sig : Option (List Int)) :
    Option (Int × Int) :=
  match runMain prog 5000 (input ds rp sig) [] with
  | .done (.ok e, _) => some (e.state.gv "kind",
      if e.state.gv "kind" = 1 then e.state.gv "res" else -1)
  | _ => none

instance (γ : GlobalState) (d : Nat) : Decidable (Ends γ d) := by unfold Ends; exact inferInstance
instance (γ : GlobalState) (d : Nat) : Decidable (Same γ d) := by unfold Same; exact inferInstance
instance (γ : GlobalState) (d : Nat) : Decidable (Matches γ d) := by
  unfold Matches; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by unfold spec; exact inferInstance

def fees : List (List Int × List Int) := [([1, 2], [3]), ([1, 2], [3, 3])]

example : result fees [2] none = some (2, -1) := by decide
example : result fees [2] (some [3]) = some (1, 0) := by decide
example : result fees [4] none = some (0, -1) := by decide
example : result fees [1, 2] (some [3, 3]) = some (1, 1) := by decide
example : result fees [5, 1, 2] none = some (0, -1) := by decide
example : result [] [2] none = some (0, -1) := by decide
example : result [([2], [3]), ([1, 2], [])] [2] (some []) = some (1, 1) := by decide

example : spec.post (input fees [2] (some [3]))
    (.ok (((input fees [2] (some [3])).updGVar "kind" 1).updGVar "res" 0)) := by
  decide
example : spec.post (input fees [2] none) (.ok ((input fees [2] none).updGVar "kind" 2)) := by
  decide
example : ¬ spec.post (input fees [2] none)
    (.ok (((input fees [2] none).updGVar "kind" 1).updGVar "res" 0)) := by
  decide

/-! ## Proof -/

/-- The arrays have the lengths `prog` gives them, and the slices are well formed. -/
def WfG (γ : GlobalState) : Prop :=
  0 ≤ γ.vars "nd" ∧ 0 ≤ γ.vars "rn" ∧ 0 ≤ γ.vars "sn" ∧
    (γ.arrs "doff").length = (γ.vars "nd" + 1).toNat ∧
    (γ.arrs "toff").length = (γ.vars "nd" + 1).toNat ∧
    (γ.arrs "dp").length = (γ.vars "pn").toNat ∧ (γ.arrs "dt").length = (γ.vars "tn").toNat ∧
    (γ.arrs "rp").length = (γ.vars "rn").toNat ∧ (γ.arrs "rs").length = (γ.vars "sn").toNat ∧
    ∀ d : Nat, d < (γ.vars "nd").toNat →
      0 ≤ (γ.arrs "doff")[d]?.getD 0 ∧
      (γ.arrs "doff")[d]?.getD 0 ≤ (γ.arrs "doff")[d + 1]?.getD 0 ∧
      (γ.arrs "doff")[d + 1]?.getD 0 ≤ γ.vars "pn" ∧
      0 ≤ (γ.arrs "toff")[d]?.getD 0 ∧
      (γ.arrs "toff")[d]?.getD 0 ≤ (γ.arrs "toff")[d + 1]?.getD 0 ∧
      (γ.arrs "toff")[d + 1]?.getD 0 ≤ γ.vars "tn"

def endsSpec : Contract :=
  .returning (fun i => WfG i.1 ∧ 0 ≤ i.2.headD 0 ∧ i.2.headD 0 < i.1.vars "nd")
    fun i v γ' => γ' = i.1 ∧ (v = 1 ↔ Ends i.1 (i.2.headD 0).toNat)

def sameSpec : Contract :=
  .returning (fun i => WfG i.1 ∧ 0 ≤ i.2.headD 0 ∧ i.2.headD 0 < i.1.vars "nd")
    fun i v γ' => γ' = i.1 ∧ (v = 1 ↔ Same i.1 (i.2.headD 0).toNat)

def specs : List (PName × Contract) := [("ends", endsSpec), ("same", sameSpec)]

/-! ### `ends` and `same` -/

/-- `ends`' loop: `rp[0..k)` agrees with the end of the path; `ok = 0` marks a difference at `k`. -/
def EInv (γ : GlobalState) (hi : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "hi" = hi ∧ 0 ≤ τ.lv "k" ∧ τ.lv "k" ≤ γ.vars "rn" ∧
    (τ.lv "ok" = 0 ∨ τ.lv "ok" = 1) ∧
    (∀ q : Nat, q < (τ.lv "k").toNat →
      (γ.arrs "dp")[(hi - γ.vars "rn" + q).toNat]?.getD 0 = (γ.arrs "rp")[q]?.getD 0) ∧
    (τ.lv "ok" = 0 → τ.lv "k" < γ.vars "rn" ∧
      (γ.arrs "dp")[(hi - γ.vars "rn" + τ.lv "k").toNat]?.getD 0 ≠
        (γ.arrs "rp")[(τ.lv "k").toNat]?.getD 0)

/-- `same`'s loop, as `EInv`. -/
def SInv (γ : GlobalState) (lo : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "lo" = lo ∧ 0 ≤ τ.lv "k" ∧ τ.lv "k" ≤ γ.vars "sn" ∧
    (τ.lv "ok" = 0 ∨ τ.lv "ok" = 1) ∧
    (∀ q : Nat, q < (τ.lv "k").toNat →
      (γ.arrs "rs")[q]?.getD 0 = (γ.arrs "dt")[(lo + q).toNat]?.getD 0) ∧
    (τ.lv "ok" = 0 → τ.lv "k" < γ.vars "sn" ∧
      (γ.arrs "rs")[(τ.lv "k").toNat]?.getD 0 ≠ (γ.arrs "dt")[(lo + τ.lv "k").toNat]?.getD 0)

set_option maxHeartbeats 2000000 in
theorem body_ends : ProcWp (specContracts prog.table specs) endsSpec prog.table "ends" := by
  refine ⟨ends, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [d], _ =>
    obtain ⟨hwf, hd0, hdn⟩ := hpre
    change WfG γ at hwf
    change 0 ≤ d at hd0
    change d < γ.vars "nd" at hdn
    obtain ⟨hnd, hrn, -, hldoff, -, hldp, -, hlrp, -, hoff⟩ := hwf
    obtain ⟨hlo0, hlohi, hhip, -, -, -⟩ := hoff d.toNat (by omega)
    have hd1 : (d + 1).toNat = d.toNat + 1 := by omega
    have hb0 : d.toNat < (γ.arrs "doff").length := by omega
    have hb1 : (d + 1).toNat < (γ.arrs "doff").length := by omega
    have hd10 : 0 ≤ d + 1 := by omega
    simp only [ends, endsSpec]
    wp_step [hd0, hb0]
    wp_step [hd10, hb1]
    wp_if h
    · rw [hd1] at h
      have hn : ¬ Ends γ d.toNat := fun hE => absurd hE.1 (by omega)
      wp_steps
      wp_eval
      first
        | exact ⟨rfl, ⟨False.elim, fun hE => absurd hE hn⟩⟩
        | exact ⟨False.elim, fun hE => absurd hE hn⟩
        | exact ⟨rfl, ⟨fun e => absurd e (by omega), fun hE => absurd hE hn⟩⟩
        | exact ⟨fun e => absurd e (by omega), fun hE => absurd hE hn⟩
        | exact ⟨rfl, hn⟩
        | exact hn
    · rw [hd1] at h
      wp_steps
      wp_while EInv γ ((γ.arrs "doff")[d.toNat + 1]?.getD 0)
      case init =>
        wp_eval [EInv]
        and_intros
        all_goals first | rfl | omega | (rw [hd1]) | (intro q hq; omega) | (intro hx; exfalso; omega) | skip
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨g, l⟩ ⟨hg, hhi, hk0, hkn, hok, hagree, hdiff⟩ hguard
        obtain rfl : γ = g := hg.symm
        wp_eval at hguard hhi hk0 hkn hok hagree hdiff
        have hr0 : 0 ≤ l "hi" - γ.vars "rn" + l "k" := by omega
        have hr : (l "hi" - γ.vars "rn" + l "k").toNat < (γ.arrs "dp").length := by omega
        have hq : (l "k").toNat < (γ.arrs "rp").length := by omega
        wp_if h2
        · have h2 : (γ.arrs "dp")[(l "hi" - γ.vars "rn" + l "k").toNat]?.getD 0 = (γ.arrs "rp")[(l "k").toNat]?.getD 0 := by
            first | exact h2 | exact h2.2 | exact h2.2.2 | exact h2.2.2.2 | exact h2.2.2.2.2
          wp_steps
          wp_eval [EInv]
          and_intros
          all_goals first | rfl | omega | (intro hx; exfalso; omega) | skip
          intro q hq'
          by_cases e : q < (l "k").toNat
          · exact hagree q e
          · have : q = (l "k").toNat := by omega
            subst this
            rw [Int.toNat_of_nonneg hk0, ← hhi]
            exact h2
        · have h2 : ¬ ((γ.arrs "dp")[(l "hi" - γ.vars "rn" + l "k").toNat]?.getD 0 = (γ.arrs "rp")[(l "k").toNat]?.getD 0) := by
            first | exact h2 | exact h2.2 | exact h2.2.2 | exact h2.2.2.2 | exact h2.2.2.2.2
          wp_steps
          wp_eval [EInv]
          and_intros
          all_goals first | rfl | omega | (intro hx; exfalso; omega) | skip
          all_goals first
            | exact hagree
            | (rw [← hhi]; exact h2)
            | (intro _; exact ⟨by omega, by rw [← hhi]; exact h2⟩)
            | exact ⟨by omega, by rw [← hhi]; exact h2⟩
        all_goals first | omega | (wp_eval [hr0, hr, hk0, hq]; done) | (wp_eval; omega)
      case exit =>
        rintro ⟨g, l⟩ ⟨hg, hhi, hk0, hkn, hok, hagree, hdiff⟩ hguard
        obtain rfl : γ = g := hg.symm
        wp_eval at hguard hhi hk0 hkn hok hagree hdiff
        have hiff : l "ok" = 1 ↔ Ends γ d.toNat := by
          refine ⟨fun e => ⟨by omega, fun q hq => hagree q (by omega)⟩, fun hE => ?_⟩
          rcases hok with h0 | h1
          · exfalso
            obtain ⟨hlt, hne⟩ := hdiff h0
            apply hne
            have := hE.2 (l "k").toNat (by omega)
            rwa [Int.toNat_of_nonneg hk0] at this
          · exact h1
        wp_steps
        wp_eval
        first
          | exact ⟨rfl, hiff⟩
          | exact hiff

set_option maxHeartbeats 2000000 in
theorem body_same : ProcWp (specContracts prog.table specs) sameSpec prog.table "same" := by
  refine ⟨same, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [d], _ =>
    obtain ⟨hwf, hd0, hdn⟩ := hpre
    change WfG γ at hwf
    change 0 ≤ d at hd0
    change d < γ.vars "nd" at hdn
    obtain ⟨hnd, -, hsn, -, hltoff, -, hldt, -, hlrs, hoff⟩ := hwf
    obtain ⟨-, -, -, hlo0, hlohi, hhit⟩ := hoff d.toNat (by omega)
    have hd1 : (d + 1).toNat = d.toNat + 1 := by omega
    have hb0 : d.toNat < (γ.arrs "toff").length := by omega
    have hb1 : (d + 1).toNat < (γ.arrs "toff").length := by omega
    have hd10 : 0 ≤ d + 1 := by omega
    simp only [same, sameSpec]
    wp_step [hd0, hb0]
    wp_step [hd10, hb1]
    wp_if h
    · rw [hd1] at h
      have hn : ¬ Same γ d.toNat := fun hS => absurd hS.1 (by omega)
      wp_steps
      wp_eval
      first
        | exact ⟨rfl, ⟨False.elim, fun hS => absurd hS hn⟩⟩
        | exact ⟨False.elim, fun hS => absurd hS hn⟩
        | exact ⟨rfl, ⟨fun e => absurd e (by omega), fun hS => absurd hS hn⟩⟩
        | exact ⟨fun e => absurd e (by omega), fun hS => absurd hS hn⟩
        | exact ⟨rfl, hn⟩
        | exact hn
    · rw [hd1] at h
      wp_steps
      wp_while SInv γ ((γ.arrs "toff")[d.toNat]?.getD 0)
      case init =>
        wp_eval [SInv]
        and_intros
        all_goals first | rfl | omega | (intro q hq; omega) | (intro hx; exfalso; omega) | skip
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨g, l⟩ ⟨hg, hlo, hk0, hkn, hok, hagree, hdiff⟩ hguard
        obtain rfl : γ = g := hg.symm
        wp_eval at hguard hlo hk0 hkn hok hagree hdiff
        have hr0 : 0 ≤ l "lo" + l "k" := by omega
        have hr : (l "lo" + l "k").toNat < (γ.arrs "dt").length := by omega
        have hq : (l "k").toNat < (γ.arrs "rs").length := by omega
        wp_if h2
        · have h2 : (γ.arrs "rs")[(l "k").toNat]?.getD 0 = (γ.arrs "dt")[(l "lo" + l "k").toNat]?.getD 0 := by
            first | exact h2 | exact h2.2 | exact h2.2.2 | exact h2.2.2.2 | exact h2.2.2.2.2
          wp_steps
          wp_eval [SInv]
          and_intros
          all_goals first | rfl | omega | (intro hx; exfalso; omega) | skip
          intro q hq'
          by_cases e : q < (l "k").toNat
          · exact hagree q e
          · have : q = (l "k").toNat := by omega
            subst this
            rw [Int.toNat_of_nonneg hk0, ← hlo]
            exact h2
        · have h2 : ¬ ((γ.arrs "rs")[(l "k").toNat]?.getD 0 = (γ.arrs "dt")[(l "lo" + l "k").toNat]?.getD 0) := by
            first | exact h2 | exact h2.2 | exact h2.2.2 | exact h2.2.2.2 | exact h2.2.2.2.2
          wp_steps
          wp_eval [SInv]
          and_intros
          all_goals first | rfl | omega | (intro hx; exfalso; omega) | skip
          all_goals first
            | exact hagree
            | (rw [← hlo]; exact h2)
            | (intro _; exact ⟨by omega, by rw [← hlo]; exact h2⟩)
            | exact ⟨by omega, by rw [← hlo]; exact h2⟩
        all_goals first | omega | (wp_eval [hr0, hr, hk0, hq]; done) | (wp_eval; omega)
      case exit =>
        rintro ⟨g, l⟩ ⟨hg, hlo, hk0, hkn, hok, hagree, hdiff⟩ hguard
        obtain rfl : γ = g := hg.symm
        wp_eval at hguard hlo hk0 hkn hok hagree hdiff
        have hiff : l "ok" = 1 ↔ Same γ d.toNat := by
          refine ⟨fun e => ⟨by omega, fun q hq => hagree q (by omega)⟩, fun hS => ?_⟩
          rcases hok with h0 | h1
          · exfalso
            obtain ⟨hlt, hne⟩ := hdiff h0
            apply hne
            have := hS.2 (l "k").toNat (by omega)
            rwa [Int.toNat_of_nonneg hk0] at this
          · exact h1
        wp_steps
        wp_eval
        first
          | exact ⟨rfl, hiff⟩
          | exact hiff

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_ends
  · split at hs
    · cases hs; subst_vars; exact body_same
    · cases hs

/-! ### The filter loop of `main` -/

/-- What `cnt` and `first` say about the declarations below `i`. -/
@[irreducible] def Cnt (γ : GlobalState) (i c f : Int) : Prop :=
  (c = 0 → ∀ d : Nat, d < i.toNat → ¬ Matches γ d) ∧
    (c = 1 → 0 ≤ f ∧ f < i ∧ Matches γ f.toNat ∧
      ∀ d : Nat, d < i.toNat → Matches γ d → d = f.toNat) ∧
    (2 ≤ c → ∃ d₂ : Nat, d₂ < i.toNat ∧ ∃ d₁ : Nat, d₁ < d₂ ∧ Matches γ d₁ ∧ Matches γ d₂)

theorem cnt_init (γ : GlobalState) (i c f : Int) (hi : i = 0) (hc : c = 0) : Cnt γ i c f := by
  subst hi hc
  unfold Cnt
  exact ⟨fun _ d hd => absurd hd (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega)⟩

theorem cnt_skip (γ : GlobalState) (i c f : Int) (hi : 0 ≤ i) (h : Cnt γ i c f)
    (hM : ¬ Matches γ i.toNat) : Cnt γ (i + 1) c f := by
  unfold Cnt at h ⊢
  obtain ⟨h0, h1, h2⟩ := h
  have e : (i + 1).toNat = i.toNat + 1 := by omega
  refine ⟨fun hc d hd => ?_, fun hc => ?_, fun hc => ?_⟩
  · rw [e] at hd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | hd
    · exact h0 hc d hd
    · subst hd; exact hM
  · obtain ⟨hf0, hfi, hfM, hall⟩ := h1 hc
    refine ⟨hf0, by omega, hfM, fun d hd hMd => ?_⟩
    rw [e] at hd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | hd
    · exact hall d hd hMd
    · subst hd; exact absurd hMd hM
  · obtain ⟨d₂, hd₂, rest⟩ := h2 hc
    exact ⟨d₂, by omega, rest⟩

theorem cnt_first (γ : GlobalState) (i c f : Int) (hi : 0 ≤ i) (hc : c = 0) (h : Cnt γ i c f)
    (hM : Matches γ i.toNat) : Cnt γ (i + 1) (c + 1) i := by
  unfold Cnt at h ⊢
  obtain ⟨h0, -, -⟩ := h
  have e : (i + 1).toNat = i.toNat + 1 := by omega
  refine ⟨fun hc' => absurd hc' (by omega), fun _ => ⟨hi, by omega, hM, fun d hd hMd => ?_⟩,
    fun hc' => absurd hc' (by omega)⟩
  rw [e] at hd
  rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | hd
  · exact absurd hMd (h0 hc d hd)
  · exact hd

theorem cnt_more (γ : GlobalState) (i c f : Int) (hi : 0 ≤ i) (hc : 1 ≤ c) (h : Cnt γ i c f)
    (hM : Matches γ i.toNat) : Cnt γ (i + 1) (c + 1) f := by
  unfold Cnt at h ⊢
  obtain ⟨-, h1, h2⟩ := h
  refine ⟨fun hc' => absurd hc' (by omega), fun hc' => absurd hc' (by omega), fun _ => ?_⟩
  by_cases hc1 : c = 1
  · obtain ⟨hf0, hfi, hfM, -⟩ := h1 hc1
    exact ⟨i.toNat, by omega, f.toNat, by omega, hfM, hM⟩
  · obtain ⟨d₂, hd₂, rest⟩ := h2 (by omega)
    exact ⟨d₂, by omega, rest⟩

/-- `main`'s loop: globals unchanged, `i` in range, and `Cnt`. -/
def MInv (γ : GlobalState) (τ : State) : Prop :=
  τ.glob = γ ∧ 0 ≤ τ.lv "i" ∧ τ.lv "i" ≤ γ.vars "nd" ∧ 0 ≤ τ.lv "cnt" ∧
    Cnt γ (τ.lv "i") (τ.lv "cnt") (τ.lv "first")

/-! ## The theorem -/

set_option maxHeartbeats 4000000 in
theorem matchSymbol_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hdoff := hlen "doff"
  have hdp := hlen "dp"
  have htoff := hlen "toff"
  have hdt := hlen "dt"
  have hrp := hlen "rp"
  have hrs := hlen "rs"
  simp [prog, findSize, evalExpr, IntBinOp.apply] at hdoff hdp htoff hdt hrp hrs
  simp only [spec] at hpre
  wp_eval at hpre
  obtain ⟨hnd, hrn, hsn, hoff⟩ := hpre
  have hwf : WfG ⟨gv, contents⟩ := by
    refine ⟨hnd, hrn, hsn, ?_, ?_, ?_, ?_, ?_, ?_, fun d hd => ?_⟩
    all_goals first | (simp only []; omega) | skip
    have := hoff d hd
    simpa [List.getD_eq_getElem?_getD] using this
  simp only [main]
  wp_steps
  wp_while MInv ⟨gv, contents⟩
  case init =>
    wp_eval [MInv]
    and_intros
    all_goals first | rfl | omega | exact cnt_init _ _ _ _ rfl rfl | skip
  case guard => intro τ _; wp_eval
  case body =>
    rintro ⟨g, l⟩ ⟨hg, hi0, hin, hc0, hcnt⟩ hguard
    obtain rfl : g = ⟨gv, contents⟩ := hg
    wp_eval at hguard hi0 hin hc0 hcnt
    wp_call
    case pre => wp_eval; exact ⟨hwf, hi0, hguard⟩
    case post =>
      intro v γ₁ ⟨hγ₁, hv⟩
      subst hγ₁
      try simp only [List.headD_cons] at hv
      wp_steps
      wp_if h1
      · wp_call
        case pre => wp_eval; exact ⟨hwf, hi0, hguard⟩
        case post =>
          intro s γ₂ ⟨hγ₂, hs⟩
          subst hγ₂
          try simp only [List.headD_cons] at hs
          wp_steps
          wp_if h2
          · have hM : Matches ⟨gv, contents⟩ (l "i").toNat :=
              ⟨hv.mp (by omega), fun _ => hs.mp (by omega)⟩
            wp_if h3
            · wp_steps
              wp_eval [MInv]
              and_intros
              all_goals first | rfl | omega | exact cnt_first _ _ _ _ hi0 (by omega) hcnt hM | skip
            · wp_steps
              wp_eval [MInv]
              and_intros
              all_goals first | rfl | omega | exact cnt_more _ _ _ _ hi0 (by omega) hcnt hM | skip
          · have hM : ¬ Matches ⟨gv, contents⟩ (l "i").toNat :=
              fun hm => by
                have := hs.mpr (hm.2 (by show gv "hasSig" = 1; omega)); omega
            wp_steps
            wp_eval [MInv]
            and_intros
            all_goals first | rfl | omega | exact cnt_skip _ _ _ _ hi0 hcnt hM | skip
      · wp_steps
        wp_if h2
        · have hM : Matches ⟨gv, contents⟩ (l "i").toNat :=
            ⟨hv.mp (by omega), fun hh => by have hh' : gv "hasSig" = 1 := hh; omega⟩
          wp_if h3
          · wp_steps
            wp_eval [MInv]
            and_intros
            all_goals first | rfl | omega | exact cnt_first _ _ _ _ hi0 (by omega) hcnt hM | skip
          · wp_steps
            wp_eval [MInv]
            and_intros
            all_goals first | rfl | omega | exact cnt_more _ _ _ _ hi0 (by omega) hcnt hM | skip
        · have hM : ¬ Matches ⟨gv, contents⟩ (l "i").toNat :=
            fun hm => by have := hv.mpr hm.1; omega
          wp_steps
          wp_eval [MInv]
          and_intros
          all_goals first | rfl | omega | exact cnt_skip _ _ _ _ hi0 hcnt hM | skip
  case exit =>
    rintro ⟨g, l⟩ ⟨hg, hi0, hin, hc0, hcnt⟩ hguard
    obtain rfl : g = ⟨gv, contents⟩ := hg
    wp_eval at hguard hi0 hin hc0 hcnt
    have hi : l "i" = gv "nd" := by omega
    rw [hi] at hcnt
    unfold Cnt at hcnt
    obtain ⟨h0, h1, h2⟩ := hcnt
    wp_if h
    · wp_steps
      simp only [spec]
      refine Or.inr (Or.inl ⟨by wp_eval, fun d hd => h0 (by omega) d hd⟩)
    · wp_if h'
      · wp_steps
        simp only [spec]
        refine Or.inr (Or.inr ⟨by wp_eval, h2 (by omega)⟩)
      · wp_steps
        simp only [spec]
        obtain ⟨hf0, hfi, hfM, hall⟩ := h1 (by omega)
        refine Or.inl ⟨by wp_eval, by wp_eval; omega, by wp_eval; omega, ?_, ?_⟩
        · wp_eval; exact hfM
        · wp_eval; exact hall

end Leadline.MatchSymbol
