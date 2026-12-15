/-
Leadline run: `verdictName` in `packages/core/src/state.ts` (copied unchanged
as `state.ts`), against the rule "Each verdict has a name of its own"
(pattern: total).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.VerdictName

open LHL LHL.WP LHL.Interp

/-! ## Encoding

`Verdict` is the literal union `0 | 1 | 2` (`PASS`, `WARN`, `FAIL`), so a
verdict is an integer.  The result is one of three string literals, which
callers only print or compare, so each is an integer of its own: `'pass'` is
10, `'warn'` 11 and `'fail'` 12.  The nested conditional
`verdict === PASS ? 'pass' : verdict === WARN ? 'warn' : 'fail'` becomes a
`WHEN … RETURN` chain with the last branch as the fall-through return.

The rule compares the names of two verdicts, so the harness `main` names the
verdict `x` (global `a`) and the verdict `y` (global `b`). -/

def verdictName : Proc where
  params := ["verdict"]
  locals := []
  body :=
    WHEN (V "verdict" ==? 0) (RETURN 10) ;;
    WHEN (V "verdict" ==? 1) (RETURN 11) ;;
    RETURN 12

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "verdictName" [G "x"] ;;
    G "a" ::= V "t" ;;
    "t" ::= CALL "verdictName" [G "y"] ;;
    G "b" ::= V "t"

def prog : Program where
  ints := ["x", "y", "a", "b"]
  arrays := []
  procs := [("main", main), ("verdictName", verdictName)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Each verdict has a name of its own".
`Assumes: each verdict is 0 (pass), 1 (warn) or 2 (fail)`.

`pre`: `x` and `y` are verdicts, `0..2`.  `post`: each verdict gets the name
of its own: 0 `'pass'` (10), 1 `'warn'` (11), 2 `'fail'` (12), for both
calls; and two different verdicts get different names. -/

/-- The name of verdict `v`: `'pass'`, `'warn'` and `'fail'` are 10, 11 and 12. -/
def Named (v n : Int) : Prop := (v = 0 → n = 10) ∧ (v = 1 → n = 11) ∧ (v = 2 → n = 12)

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "x" ∧ σ.gv "x" ≤ 2 ∧ 0 ≤ σ.gv "y" ∧ σ.gv "y" ≤ 2
  post := fun σ e =>
    Named (σ.gv "x") (e.state.gv "a") ∧ Named (σ.gv "y") (e.state.gv "b") ∧
    (σ.gv "x" ≠ σ.gv "y" → e.state.gv "a" ≠ e.state.gv "b")


/-! ## Checks against the tests

The rule's scenario: the verdicts 0, 1 and 2 are named "pass", "warn" and
"fail".  The interpreter runs the encoding on them, and `post` accepts the
expected names and rejects two verdicts sharing one. -/

instance (v n : Int) : Decidable (Named v n) := by unfold Named; exact inferInstance

def input (x y : Int) : State :=
  mkEntry prog (vals [("x", x), ("y", y)]) (arrs [])

/-- `(a, b)` after running `main` on `x` and `y`, or `none` on a fault. -/
def result (x y : Int) : Option (Int × Int) :=
  match runMain prog 100 (input x y) [] with
  | .done (.ok e, _) => some (e.state.gv "a", e.state.gv "b")
  | _ => none

example : result 0 1 = some (10, 11) := by decide
example : result 2 2 = some (12, 12) := by decide
example : result 1 2 = some (11, 12) := by decide
example : spec.post (input 0 2) (.ok (((input 0 2).updGVar "a" 10).updGVar "b" 12)) := by
  simp only [spec]; decide
example : ¬ spec.post (input 0 2) (.ok (((input 0 2).updGVar "a" 10).updGVar "b" 10)) := by
  simp only [spec]; decide
example : ¬ spec.post (input 1 1) (.ok (((input 1 1).updGVar "a" 12).updGVar "b" 12)) := by
  simp only [spec]; decide

/-! ## Proof -/

def verdictNameSpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ 2)
    fun i v γ' => γ' = i.1 ∧ Named (i.2.headD 0) v

def specs : List (PName × Contract) := [("verdictName", verdictNameSpec)]

theorem body_verdictName :
    ProcWp (specContracts prog.table specs) verdictNameSpec prog.table "verdictName" := by
  refine ⟨verdictName, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [v], _ =>
    obtain ⟨h0, h2⟩ := hpre
    simp only [List.headD_cons] at h0 h2
    simp only [verdictName, verdictNameSpec]
    iterate 2
      all_goals (try wp_steps)
      all_goals (try wp_if h)
      all_goals (try (refine WpD.seq (fun _ => False) ?_ (fun _ h => h.elim); refine WpD.retv rfl ?_))
    all_goals (try wp_steps)
    all_goals (try simp only [onOk, Contract.returning, Named, List.headD_cons])
    all_goals (try wp_eval)
    all_goals (and_intros <;> first | rfl | omega | (intro _; omega))

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_verdictName
  · cases hs

/-! ## The theorem -/

theorem verdictName_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  simp only [spec] at hpre
  wp_eval at hpre
  obtain ⟨hx0, hx2, hy0, hy2⟩ := hpre
  simp only [main]
  wp_call
  case pre => wp_eval; omega
  case post =>
    intro a γ₁ ⟨hγ₁, ha⟩
    subst hγ₁
    wp_steps
    wp_call
    case pre => wp_eval; omega
    case post =>
      intro b γ₂ ⟨hγ₂, hb⟩
      subst hγ₂
      wp_steps
      simp only [spec]
      wp_eval at ha hb ⊢
      obtain ⟨ha0, ha1, ha2⟩ := ha
      obtain ⟨hb0, hb1, hb2⟩ := hb
      refine ⟨⟨ha0, ha1, ha2⟩, ⟨hb0, hb1, hb2⟩, fun hne => ?_⟩
      omega

end Leadline.VerdictName
