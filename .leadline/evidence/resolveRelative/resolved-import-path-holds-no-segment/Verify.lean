/-
Leadline run: `resolveRelative` in `packages/core/src/lint.ts` (copied
unchanged as `lint.ts`), against the rule "A resolved import path holds no .
or .. segment" (pattern: bounds).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.ResolveRelative

open LHL LHL.WP LHL.Interp

/-! ## Encoding

A path is the list of its `/`-separated segments, which is what
`split('/')` returns: a string and that list determine each other, and the
list always has at least one segment.  The code compares a segment only with
`'..'`, `'.'` and `''`, so each segment is an integer: `''` is 0, `'.'` is
1, `'..'` is 2, and every other string is some other integer, distinct
strings distinct integers.  `fromFile` is the global array `f` (`nf`
segments) and `specifier` the global array `s` (`ns` segments).

`parts` is the global array `parts` with its length `p`; its capacity
`nf + ns` is more than the list can reach (`nf - 1` segments, then at most
one more per segment of the specifier).  `slice(0, -1)` copies the first
`nf - 1` segments of `f`; `push` writes at `p` and adds one; `pop` on a
non-empty list drops the last segment (`p` minus one) and on an empty list
does nothing.  The procedure returns `p`: the result `parts.join('/')` is
`parts[0..p)` joined by `/`, and since no part holds a `/`, the segments of
the result are exactly `parts[0..p)` (or the one segment `''` when `p` is
0).  The harness `main` stores `p` in `len`. -/

def resolveRelative : Proc where
  params := []
  locals := ["p", "i", "x"]
  body :=
    "p" ::= 0 ;;
    WHILE (V "p" <? G "nf" - 1)
      (A "parts" (V "p") ::= A "f" (V "p") ;; "p" ::= V "p" + 1) ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? G "ns")
      ("x" ::= A "s" (V "i") ;;
        IF (V "x" ==? 2)
          (WHEN (V "p" >? 0) ("p" ::= V "p" - 1))
          (WHEN (V "x" !=? 1 &&? V "x" !=? 0) (A "parts" (V "p") ::= V "x" ;; "p" ::= V "p" + 1)) ;;
        "i" ::= V "i" + 1) ;;
    RETURN (V "p")

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "resolveRelative" [] ;;
    G "len" ::= V "t"

def prog : Program where
  ints := ["nf", "ns", "len"]
  arrays := [("f", G "nf"), ("s", G "ns"), ("parts", G "nf" + G "ns")]
  procs := [("main", main), ("resolveRelative", resolveRelative)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "A resolved import path holds no . or .. segment".
`Assumes: the importing file's path holds no . or .. segment`; `Assumes: the
specifier is any string`.

`pre`: both paths have at least one segment (`split` never returns an empty
list), and no segment of `fromFile` is `'.'` (1) or `'..'` (2); the
specifier's segments are any integers.  `post`: the call returns without
fault, and no segment of the result, `parts[0..len)`, is `'.'` or `'..'`. -/

def spec : Spec where
  pre := fun σ => 1 ≤ σ.gv "nf" ∧ 1 ≤ σ.gv "ns" ∧
    ∀ k : Nat, k < (σ.gv "nf").toNat → (σ.arr "f").getD k 0 ≠ 1 ∧ (σ.arr "f").getD k 0 ≠ 2
  post := fun _ e => 0 ≤ e.state.gv "len" ∧
    ∀ q : Nat, q < (e.state.gv "len").toNat →
      (e.state.arr "parts").getD q 0 ≠ 1 ∧ (e.state.arr "parts").getD q 0 ≠ 2

/-! ## Checks against the tests

The rule's scenario: `./../adapters/db` from `src/domain/fees/fee.ts` (`src`
10, `domain` 11, `fees` 12, `fee.ts` 13, `adapters` 14, `db` 15) resolves to
`src/domain/adapters/db`.  The unit tests: `../../x/./y` from
`src/domain/a/fee.ts` is `src/x/y` (`a` 16, `x` 17, `y` 18), and `.` from
`fee.ts` is the empty path.  Also: `..` past the top stops there, an
absolute path keeps its leading empty segment, and empty segments of the
specifier are skipped.  `post` accepts the scenario's result and rejects one
holding `..`. -/

def input (f s : List Int) : State :=
  mkEntry prog (vals [("nf", f.length), ("ns", s.length)]) (arrs [("f", f), ("s", s)])

/-- `parts[0..len)` after running `main`, or `none` on a fault. -/
def result (f s : List Int) : Option (List Int) :=
  match runMain prog 500 (input f s) [] with
  | .done (.ok e, _) => some ((e.state.arr "parts").take (e.state.gv "len").toNat)
  | _ => none

example : result [10, 11, 12, 13] [1, 2, 14, 15] = some [10, 11, 14, 15] := by decide
example : result [10, 11, 16, 13] [2, 2, 17, 1, 18] = some [10, 17, 18] := by decide
example : result [13] [1] = some [] := by decide
example : result [13] [2, 2, 14] = some [14] := by decide
example : result [0, 20, 21] [1, 22] = some [0, 20, 22] := by decide
example : result [10, 13] [1, 23, 0, 24] = some [10, 23, 24] := by decide

def final (f s parts : List Int) : State :=
  ((input f s).updGVar "len" parts.length).updArr "parts"
    (parts ++ List.replicate (f.length + s.length - parts.length) 0)

example : spec.post (input [10, 11, 12, 13] [1, 2, 14, 15])
    (.ok (final [10, 11, 12, 13] [1, 2, 14, 15] [10, 11, 14, 15])) := by
  simp only [spec]; decide
example : ¬ spec.post (input [10, 11, 12, 13] [1, 2, 14, 15])
    (.ok (final [10, 11, 12, 13] [1, 2, 14, 15] [10, 2, 14])) := by
  simp only [spec]; decide

/-! ## Proof -/

/-- No entry of `xs[0..p)` is `'.'` (1) or `'..'` (2). -/
@[irreducible] def Clean (xs : List Int) (p : Int) : Prop :=
  ∀ q : Nat, q < p.toNat → xs[q]?.getD 0 ≠ 1 ∧ xs[q]?.getD 0 ≠ 2

theorem gs (l : List Int) (i k : Nat) (v : Int) (hi : i < l.length) :
    (l.set i v)[k]?.getD 0 = if i = k then v else l[k]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : i = k
  · subst h; simp [hi]
  · simp [h]

theorem clean_zero (xs : List Int) : Clean xs 0 := by
  unfold Clean; intro q hq; simp at hq

theorem clean_push (xs : List Int) (p x : Int) (hp : 0 ≤ p) (hl : p.toNat < xs.length)
    (hc : Clean xs p) (h1 : x ≠ 1) (h2 : x ≠ 2) : Clean (xs.set p.toNat x) (p + 1) := by
  unfold Clean at hc ⊢
  intro q hq
  rw [gs _ _ _ _ hl]
  by_cases e : p.toNat = q
  · rw [if_pos e]; exact ⟨h1, h2⟩
  · rw [if_neg e]; exact hc q (by omega)

theorem clean_pop (xs : List Int) (p : Int) (hc : Clean xs p) : Clean xs (p - 1) := by
  unfold Clean at hc ⊢
  intro q hq; exact hc q (by omega)

def rrSpec : Contract :=
  .returning
    (fun i => 1 ≤ i.1.vars "nf" ∧ 1 ≤ i.1.vars "ns" ∧
      (i.1.arrs "f").length = (i.1.vars "nf").toNat ∧
      (i.1.arrs "s").length = (i.1.vars "ns").toNat ∧
      (i.1.arrs "parts").length = (i.1.vars "nf" + i.1.vars "ns").toNat ∧
      ∀ k : Nat, k < (i.1.vars "nf").toNat →
        (i.1.arrs "f")[k]?.getD 0 ≠ 1 ∧ (i.1.arrs "f")[k]?.getD 0 ≠ 2)
    fun _ v γ' => 0 ≤ v ∧ Clean (γ'.arrs "parts") v

def specs : List (PName × Contract) := [("resolveRelative", rrSpec)]

/-- `slice(0, -1)`: `parts[0..p)` copied from `f`, none of it `.` or `..`. -/
def inv1 (γ : GlobalState) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.glob.arrs "f" = γ.arrs "f" ∧ τ.glob.arrs "s" = γ.arrs "s" ∧
    (τ.glob.arrs "parts").length = (γ.arrs "parts").length ∧
    0 ≤ τ.lv "p" ∧ τ.lv "p" ≤ γ.vars "nf" - 1 ∧ Clean (τ.glob.arrs "parts") (τ.lv "p")

/-- The specifier's first `i` segments done; `p` grew by at most one per segment. -/
def inv2 (γ : GlobalState) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.glob.arrs "s" = γ.arrs "s" ∧
    (τ.glob.arrs "parts").length = (γ.arrs "parts").length ∧
    0 ≤ τ.lv "i" ∧ τ.lv "i" ≤ γ.vars "ns" ∧
    0 ≤ τ.lv "p" ∧ τ.lv "p" ≤ γ.vars "nf" - 1 + τ.lv "i" ∧ Clean (τ.glob.arrs "parts") (τ.lv "p")

set_option maxHeartbeats 1000000 in
theorem body_resolveRelative :
    ProcWp (specContracts prog.table specs) rrSpec prog.table "resolveRelative" := by
  refine ⟨resolveRelative, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [], _ =>
    obtain ⟨hnf, hns, hf, hs, hparts, hclean⟩ := hpre
    dsimp only at hnf hns hf hs hparts hclean
    simp only [resolveRelative, rrSpec]
    wp_steps
    wp_while inv1 γ
    case init =>
      simp only [inv1]; wp_eval
      exact ⟨by omega, clean_zero _⟩
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hv, hfv, hsv, hpl, hp0, hpn, hc⟩ hg
      wp_eval at hg hv hfv hsv hpl hp0 hpn
      change Clean (g.arrs "parts") (l "p") at hc
      have hgnf : g.vars "nf" = γ.vars "nf" := by rw [hv]
      have hbf : (l "p").toNat < (g.arrs "f").length := by rw [hfv]; omega
      have hbp : (l "p").toNat < (g.arrs "parts").length := by rw [hpl, hparts]; omega
      have hfp := hclean (l "p").toNat (by omega)
      wp_steps [hp0, hbf, hbp]
      wp_eval [inv1]
      refine ⟨hv, hfv, hsv, by first | exact hpl | (rw [List.length_set]; exact hpl), by omega,
        by omega, ?_⟩
      exact clean_push _ _ _ hp0 hbp hc (by rw [hfv]; exact hfp.1) (by rw [hfv]; exact hfp.2)
    case exit =>
      rintro ⟨g, l⟩ ⟨hv, hfv, hsv, hpl, hp0, hpn, hc⟩ hg
      wp_eval at hg hv hfv hsv hpl hp0 hpn
      change Clean (g.arrs "parts") (l "p") at hc
      have hgnf : g.vars "nf" = γ.vars "nf" := by rw [hv]
      wp_steps
      wp_while inv2 γ
      case init =>
        simp only [inv2]; wp_eval
        exact ⟨hv, hsv, hpl, by omega, by omega, by omega, hc⟩
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨g, l⟩ ⟨hv, hsv, hpl, hi0, hin, hp0, hpi, hc⟩ hg
        wp_eval at hg hv hsv hpl hi0 hin hp0 hpi
        change Clean (g.arrs "parts") (l "p") at hc
        have hgns : g.vars "ns" = γ.vars "ns" := by rw [hv]
        have hbs : (l "i").toNat < (g.arrs "s").length := by rw [hsv]; omega
        have hbp : (l "p").toNat < (g.arrs "parts").length := by rw [hpl, hparts]; omega
        wp_step [hi0, hbs]
        wp_if h1
        · wp_if h2
          · wp_steps
            wp_eval [inv2]
            exact ⟨hv, hsv, hpl, by omega, by omega, by omega, by omega, clean_pop _ _ hc⟩
          · wp_steps
            wp_eval [inv2]
            exact ⟨hv, hsv, hpl, by omega, by omega, by omega, by omega, hc⟩
        · wp_if h2
          · wp_steps [hp0, hbp]
            wp_eval [inv2]
            refine ⟨hv, hsv, by first | exact hpl | (rw [List.length_set]; exact hpl), by omega,
              by omega, by omega, by omega, ?_⟩
            exact clean_push _ _ _ hp0 hbp hc (by omega) (by omega)
          · wp_steps
            wp_eval [inv2]
            exact ⟨hv, hsv, hpl, by omega, by omega, by omega, by omega, hc⟩
      case exit =>
        rintro ⟨g, l⟩ ⟨hv, hsv, hpl, hi0, hin, hp0, hpi, hc⟩ hg
        wp_eval at hg hv hsv hpl hi0 hin hp0 hpi
        change Clean (g.arrs "parts") (l "p") at hc
        wp_steps
        try simp only [onOk, Contract.returning]
        try wp_eval
        exact ⟨hp0, hc⟩

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_resolveRelative
  · cases hs

/-! ## The theorem -/

theorem resolveRelative_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hf := hlen "f"
  have hs := hlen "s"
  have hparts := hlen "parts"
  simp [prog, findSize, evalExpr, IntBinOp.apply] at hf hs hparts
  simp only [spec] at hpre
  obtain ⟨hnf, hns, hclean⟩ := hpre
  wp_eval at hnf hns hclean
  try simp only [List.getD_eq_getElem?_getD] at hclean
  simp only [main]
  wp_call
  case pre => wp_eval; exact ⟨hnf, hns, hf, hs, hparts, hclean⟩
  case post =>
    intro v γ₁ ⟨hv0, hc⟩
    wp_steps
    simp only [spec]
    wp_eval
    unfold Clean at hc
    exact ⟨hv0, hc⟩

end Leadline.ResolveRelative
