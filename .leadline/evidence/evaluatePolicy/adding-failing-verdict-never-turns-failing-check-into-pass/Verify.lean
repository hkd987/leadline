/-
Leadline dogfood run: `evaluatePolicy` in `packages/core/src/state.ts`
(copied unchanged as `state.ts`), against the rule "Adding a failing verdict
never turns a failing check into a pass" (pattern: monotonic).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.EvaluatePolicy

open LHL LHL.WP LHL.Interp

/-! ## Encoding

`Verdict` is the literal union `0 | 1 | 2` (`PASS`, `WARN`, `FAIL`), so each
verdict is an integer.  The `readonly Verdict[]` argument is the global
array `vs`; a call on the first `n` verdicts passes `n`, and the procedure
reads `vs[0..n)`.  `for (const v of verdicts)` becomes a `WHILE` over an
index, `v > worst` an integer comparison, and the function returns `worst`.

The rule compares two calls, so the harness `main` evaluates the policy on
the first `n` verdicts (global `a`) and again after one more verdict is
added, on all `n + 1` (global `b`). -/

def evaluatePolicy : Proc where
  params := ["n"]
  locals := ["worst", "i"]
  body :=
    "worst" ::= 0 ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? V "n")
      (WHEN (A "vs" (V "i") >? V "worst") ("worst" ::= A "vs" (V "i")) ;;
        "i" ::= V "i" + 1) ;;
    RETURN (V "worst")

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "evaluatePolicy" [G "n"] ;;
    G "a" ::= V "t" ;;
    "t" ::= CALL "evaluatePolicy" [G "n" + 1] ;;
    G "b" ::= V "t"

def prog : Program where
  ints := ["n", "a", "b"]
  arrays := [("vs", G "n" + 1)]
  procs := [("main", main), ("evaluatePolicy", evaluatePolicy)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Adding a failing verdict never turns a failing check into a pass".
`Assumes: each verdict is 0 (pass), 1 (warn) or 2 (fail)`.

`pre`: `n ≥ 0` and every verdict in `vs` (the `n` verdicts and the added
one) is 0, 1 or 2.  `post`: the verdict after adding one is no better than
before (`a ≤ b`), and both are verdicts (`0 ≤ a`, `b ≤ 2`).  With `b ≤ 2`,
`a = 2` (fail) forces `b = 2`: a failing check stays failing. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧
    ∀ k : Nat, k < (σ.arr "vs").length → 0 ≤ (σ.arr "vs").getD k 0 ∧ (σ.arr "vs").getD k 0 ≤ 2
  post := fun _ e =>
    0 ≤ e.state.gv "a" ∧ e.state.gv "a" ≤ e.state.gv "b" ∧ e.state.gv "b" ≤ 2

/-! ## Checks against the tests

The rule's scenarios: "pass, pass, fail" fails; adding "pass" to
"warn, fail" still fails.  The interpreter runs the encoding on them, and
`post` accepts the expected outputs and rejects a verdict that improves. -/

def input (vs : List Int) : State :=
  mkEntry prog (vals [("n", vs.length - 1)]) (arrs [("vs", vs)])

/-- `(a, b)` after running `main` on `vs`, or `none` on a fault. -/
def result (vs : List Int) : Option (Int × Int) :=
  match runMain prog 200 (input vs) [] with
  | .done (.ok e, _) => some (e.state.gv "a", e.state.gv "b")
  | _ => none

example : result [0, 0, 2] = some (0, 2) := by decide
example : result [1, 2, 0] = some (2, 2) := by decide
example : result [2] = some (0, 2) := by decide
example : spec.post (input [1, 2, 0]) (.ok (((input [1, 2, 0]).updGVar "a" 2).updGVar "b" 2)) := by
  simp only [spec]; decide
example : ¬ spec.post (input [1, 2, 0]) (.ok (((input [1, 2, 0]).updGVar "a" 2).updGVar "b" 0)) := by
  simp only [spec]; decide

/-! ## Proof -/

/-- `v` is the least non-negative upper bound of `xs[0..n)`: the worst verdict. -/
def IsWorst (xs : List Int) (n v : Int) : Prop :=
  0 ≤ v ∧ (∀ k : Nat, k < n.toNat → xs.getD k 0 ≤ v) ∧
    ∀ u : Int, 0 ≤ u → (∀ k : Nat, k < n.toNat → xs.getD k 0 ≤ u) → v ≤ u

def evaluatePolicySpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ (i.1.arrs "vs").length)
    fun i v γ' => γ' = i.1 ∧ IsWorst (i.1.arrs "vs") (i.2.headD 0) v

def specs : List (PName × Contract) := [("evaluatePolicy", evaluatePolicySpec)]

/-- Loop invariant: `worst` is the worst verdict of `vs[0..i)`; globals unchanged. -/
def inv (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "n" = n ∧ 0 ≤ τ.lv "i" ∧ τ.lv "i" ≤ n ∧
    IsWorst (γ.arrs "vs") (τ.lv "i") (τ.lv "worst")

theorem body_evaluatePolicy :
    ProcWp (specContracts prog.table specs) evaluatePolicySpec prog.table "evaluatePolicy" := by
  refine ⟨evaluatePolicy, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [n], _ =>
    obtain ⟨hn, hxs⟩ := hpre
    simp only [List.headD_cons] at hn hxs
    simp only [evaluatePolicy, evaluatePolicySpec]
    wp_steps
    wp_while inv γ n
    case init =>
      simp only [inv, IsWorst]; wp_eval
      refine ⟨hn, fun k hk => by omega, fun u hu _ => hu⟩
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨γ', l⟩ ⟨hgl, hnv, hi0, hin, hw0, hwub, hwlub⟩ hg
      obtain rfl : γ = γ' := hgl.symm
      wp_eval at hg hnv hi0 hin hw0 hwub hwlub
      wp_if h
      · have hb : (l "i").toNat < (γ.arrs "vs").length := by omega
        wp_steps [hi0, hb]
        wp_eval [inv, IsWorst]
        and_intros
        all_goals first | rfl | omega | skip
        · intro k hk
          by_cases hk' : k < (l "i").toNat
          · have := hwub k hk'; omega
          · have : k = (l "i").toNat := by omega
            subst this; exact Int.le_refl _
        · intro u hu hub
          have := hub (l "i").toNat (by omega); omega
      · wp_steps
        wp_eval [inv, IsWorst]
        and_intros
        all_goals first | rfl | omega | skip
        · intro k hk
          by_cases hk' : k < (l "i").toNat
          · exact hwub k hk'
          · have : k = (l "i").toNat := by omega
            subst this; omega
        · intro u hu hub
          exact hwlub u hu (fun k hk => hub k (by omega))
      · omega
    case exit =>
      rintro ⟨γ', l⟩ ⟨hgl, hnv, hi0, hin, hw0, hwub, hwlub⟩ hg
      obtain rfl : γ' = γ := hgl
      wp_eval at hg hnv hi0 hin hw0 hwub hwlub
      wp_steps
      wp_eval [IsWorst]
      have hi : l "i" = n := by omega
      rw [hi] at hwub hwlub
      exact ⟨hw0, hwub, hwlub⟩

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_evaluatePolicy
  · cases hs

/-! ## The theorem -/

theorem evaluatePolicy_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hvs := hlen "vs"
  simp [prog, findSize, evalExpr, IntBinOp.apply] at hvs
  simp only [spec] at hpre
  obtain ⟨hn, hrange⟩ := hpre
  wp_eval at hn hrange
  have hc : ((contents ⟨"vs"⟩).length : Int) = gv ⟨"n"⟩ + 1 := by
    rw [hvs]; exact Int.toNat_of_nonneg (by omega)
  simp only [main]
  wp_call
  case pre => wp_eval; omega
  case post =>
    intro a γ₁ ⟨hγ₁, ha0, haub, halub⟩
    subst hγ₁
    wp_steps
    wp_call
    case pre => wp_eval; omega
    case post =>
      intro b γ₂ ⟨hγ₂, hb0, hbub, hblub⟩
      subst hγ₂
      wp_steps
      simp only [spec]
      wp_eval at ha0 haub halub hb0 hbub hblub ⊢
      refine ⟨ha0, halub _ hb0 (fun k hk => hbub k (by (try split at hk) <;> (try split) <;> omega)),
        hblub 2 (by omega) (fun k hk => (hrange k (by (try split at hk) <;> omega)).2)⟩

end Leadline.EvaluatePolicy
