/-
Leadline run: `verdictFor` in `packages/core/src/state.ts` (copied unchanged
as `state.ts`), against the rule "Enforced mode never gives a lighter verdict
than advisory mode" (pattern: monotonic).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.VerdictFor

open LHL LHL.WP LHL.Interp

/-! ## Encoding

A `State` is one of the eight strings of `STATES`; each is its index there:
`proved` 0, `stale` 1, `missing` 2, `refuted` 3, `inconclusive` 4,
`recheck-failed` 5, `orphaned` 6, `unresolved` 7.  A `Mode` is `'advisory'`
(0) or `'enforced'` (1); the code only asks whether it is `'advisory'`, so
any value but 0 is "not advisory".  `signedOff` is a boolean: 0 is `false`,
any other value `true`.  A `Verdict` is `PASS` 0, `WARN` 1 or `FAIL` 2.

The `switch` becomes a `WHEN … RETURN` chain: each group of cases is one
test, and the two conditionals inside the groups (`mode === 'advisory'`, and
`mode === 'advisory' || signedOff`) are split into the case where they hold,
which returns `WARN`, followed by the rest of the group, which returns
`FAIL`.  A state outside the eight matches no case and the function returns
`undefined`; the chain ends in `RETURN -1` for it.

The rule compares the two modes on one state, so the harness `main` calls
`verdictFor` on the state `s` and `signedOff` `so`, in advisory mode (global
`a`) and in enforced mode (global `b`). -/

def verdictFor : Proc where
  params := ["state", "mode", "signedOff"]
  locals := []
  body :=
    WHEN (V "state" ==? 0) (RETURN 0) ;;
    WHEN (V "state" ==? 3 ||? V "state" ==? 5 ||? V "state" ==? 7) (RETURN 2) ;;
    WHEN ((V "state" ==? 1 ||? V "state" ==? 2 ||? V "state" ==? 6) &&? V "mode" ==? 0)
      (RETURN 1) ;;
    WHEN (V "state" ==? 1 ||? V "state" ==? 2 ||? V "state" ==? 6) (RETURN 2) ;;
    WHEN (V "state" ==? 4 &&? (V "mode" ==? 0 ||? V "signedOff" !=? 0)) (RETURN 1) ;;
    WHEN (V "state" ==? 4) (RETURN 2) ;;
    RETURN (-1)

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "verdictFor" [G "s", 0, G "so"] ;;
    G "a" ::= V "t" ;;
    "t" ::= CALL "verdictFor" [G "s", 1, G "so"] ;;
    G "b" ::= V "t"

def prog : Program where
  ints := ["s", "so", "a", "b"]
  arrays := []
  procs := [("main", main), ("verdictFor", verdictFor)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Enforced mode never gives a lighter verdict than advisory mode".
`Assumes: the state is one of the eight Leadline states`.

`pre`: `s` is one of the eight states, `0..7`; `so` is a boolean, 0 or 1.
`post`: both results are verdicts, and the enforced one is at least the
advisory one: `0 ≤ a ≤ b ≤ 2`. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "s" ∧ σ.gv "s" ≤ 7 ∧ 0 ≤ σ.gv "so" ∧ σ.gv "so" ≤ 1
  post := fun _ e =>
    0 ≤ e.state.gv "a" ∧ e.state.gv "a" ≤ e.state.gv "b" ∧ e.state.gv "b" ≤ 2


/-! ## Checks against the tests

The rule's scenario: a "missing" rule (2) gets "warn" (1) in advisory mode and
"fail" (2) in enforced mode.  The interpreter runs the encoding on it and on
one state of each other group, and `post` accepts the scenario's verdicts and
rejects an enforced verdict lighter than the advisory one. -/

def input (s so : Int) : State :=
  mkEntry prog (vals [("s", s), ("so", so)]) (arrs [])

/-- `(a, b)` after running `main` on `s` and `so`, or `none` on a fault. -/
def result (s so : Int) : Option (Int × Int) :=
  match runMain prog 100 (input s so) [] with
  | .done (.ok e, _) => some (e.state.gv "a", e.state.gv "b")
  | _ => none

example : result 2 0 = some (1, 2) := by decide
example : result 0 1 = some (0, 0) := by decide
example : result 3 0 = some (2, 2) := by decide
example : result 4 0 = some (1, 2) := by decide
example : result 4 1 = some (1, 1) := by decide
example : result 8 0 = some (-1, -1) := by decide
example : spec.post (input 2 0) (.ok (((input 2 0).updGVar "a" 1).updGVar "b" 2)) := by
  simp only [spec]; decide
example : ¬ spec.post (input 2 0) (.ok (((input 2 0).updGVar "a" 2).updGVar "b" 1)) := by
  simp only [spec]; decide
example : ¬ spec.post (input 2 0) (.ok (((input 2 0).updGVar "a" 1).updGVar "b" 3)) := by
  simp only [spec]; decide

/-! ## Proof -/

abbrev arg (i : InitialState) (j : Nat) : Int := i.2.getD j 0

/-- What `verdictFor` returns for state `s`, mode `m` and `signedOff` `so`,
    one conjunct per group of cases. -/
def Verd (s m so v : Int) : Prop :=
  (s = 0 → v = 0) ∧
  (s = 3 ∨ s = 5 ∨ s = 7 → v = 2) ∧
  ((s = 1 ∨ s = 2 ∨ s = 6) → m = 0 → v = 1) ∧
  ((s = 1 ∨ s = 2 ∨ s = 6) → m ≠ 0 → v = 2) ∧
  (s = 4 → (m = 0 ∨ so ≠ 0) → v = 1) ∧
  (s = 4 → m ≠ 0 → so = 0 → v = 2)

def verdictForSpec : Contract :=
  .returning (fun _ => True) fun i v γ' => γ' = i.1 ∧ Verd (arg i 0) (arg i 1) (arg i 2) v

def specs : List (PName × Contract) := [("verdictFor", verdictForSpec)]

theorem body_verdictFor :
    ProcWp (specContracts prog.table specs) verdictForSpec prog.table "verdictFor" := by
  refine ⟨verdictFor, rfl, fun ⟨γ, vs⟩ hlen _ => ?_⟩
  match vs, hlen with
  | [s, m, so], _ =>
    simp only [verdictFor, verdictForSpec]
    iterate 6
      all_goals (try wp_steps)
      all_goals (try wp_if h)
      all_goals (try (refine WpD.seq (fun _ => False) ?_ (fun _ h => h.elim); refine WpD.retv rfl ?_))
    all_goals (try wp_steps)
    all_goals (try simp only [onOk, Contract.returning, Verd, arg, List.getD_cons_zero,
      List.getD_cons_succ])
    all_goals (try wp_eval)
    all_goals (and_intros <;> first | rfl | omega | (intros; omega))

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_verdictFor
  · cases hs

/-! ## The theorem -/

theorem verdictFor_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  simp only [spec] at hpre
  wp_eval at hpre
  obtain ⟨hs0, hs7, hso0, hso1⟩ := hpre
  simp only [main]
  wp_call
  case post =>
    intro a γ₁ ⟨hγ₁, ha⟩
    subst hγ₁
    wp_steps
    wp_call
    case post =>
      intro b γ₂ ⟨hγ₂, hb⟩
      subst hγ₂
      wp_steps
      simp only [spec]
      simp only [Verd, arg, List.getD_cons_zero, List.getD_cons_succ] at ha hb
      wp_eval at ha hb ⊢
      omega

end Leadline.VerdictFor
