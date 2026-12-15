/-
Leadline run: `staleReasons` in `packages/core/src/state.ts` (copied unchanged
as `state.ts`), against the rule "Stale evidence gets one reason for each hash
that changed" (pattern: conservation).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.StaleReasons

open LHL LHL.WP LHL.Interp

/-! ## Encoding

`staleReasons` reads two fields of the entry, `sourceHash` (`es`) and
`ruleHash` (`er`), and the two current hashes (`cs`, `cr`).  Hashes are
strings compared only with `===`, so each is an integer, equal integers for
equal strings.  The two reasons are string literals, which callers only print,
so each is an integer of its own: 'the function or a function it calls
changed' is 1 and 'the rule or its Assumes: lines changed' is 2.

The function builds a new array from two conditional parts.  The encoding
writes the reasons, in the same order, into the global array `r` (capacity 2,
the most there can be) and returns how many it wrote, `n`: the returned
array is `r[0..n)`.

The harness `main` calls `staleReasons` once and keeps `n` in the global `n`. -/

def staleReasons : Proc where
  params := ["es", "er", "cs", "cr"]
  locals := ["n"]
  body :=
    "n" ::= 0 ;;
    WHEN (V "es" !=? V "cs") ("r" ⟦V "n"⟧ ::= 1 ;; "n" ::= V "n" + 1) ;;
    WHEN (V "er" !=? V "cr") ("r" ⟦V "n"⟧ ::= 2 ;; "n" ::= V "n" + 1) ;;
    RETURN (V "n")

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "staleReasons" [G "es", G "er", G "cs", G "cr"] ;;
    G "n" ::= V "t"

def prog : Program where
  ints := ["es", "er", "cs", "cr", "n"]
  arrays := [("r", 2)]
  procs := [("main", main), ("staleReasons", staleReasons)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Stale evidence gets one reason for each hash that changed".
`Assumes: hashes are compared as opaque strings`.

`pre`: none; any four hashes.  `post`: the number of reasons is the number
of hashes that changed, and the reasons are, in order, 1 when the source
hash changed and 2 when the rule hash changed: one for each hash that
changed, none for a hash that did not. -/

/-- How many of the two hashes changed: the entry's `es`, `er` against the
    current `cs`, `cr`. -/
def changed (es er cs cr : Int) : Int :=
  (if es = cs then 0 else 1) + (if er = cr then 0 else 1)

/-- The reasons owed: 1 when the source hash changed, then 2 when the rule
    hash changed. -/
def owed (es er cs cr : Int) : List Int :=
  (if es = cs then [] else [1]) ++ (if er = cr then [] else [2])

def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    e.state.gv "n" = changed (σ.gv "es") (σ.gv "er") (σ.gv "cs") (σ.gv "cr") ∧
    (e.state.arr "r").take (e.state.gv "n").toNat =
      owed (σ.gv "es") (σ.gv "er") (σ.gv "cs") (σ.gv "cr")


/-! ## Checks against the tests

The rule's scenario: evidence recorded with the source hash "sha256:a" (1) and
the rule hash "sha256:r" (2), against the current hashes "sha256:b" (3) and
"sha256:s" (4), has 2 stale reasons.  The interpreter runs the encoding on it
and on one or no hash changed, and `post` accepts the scenario's reasons and
rejects a missing, an extra or a swapped reason. -/

def input (es er cs cr : Int) : State :=
  mkEntry prog (vals [("es", es), ("er", er), ("cs", cs), ("cr", cr)]) (arrs [("r", [0, 0])])

/-- `(n, r)` after running `main`, or `none` on a fault. -/
def result (es er cs cr : Int) : Option (Int × List Int) :=
  match runMain prog 100 (input es er cs cr) [] with
  | .done (.ok e, _) => some (e.state.gv "n", e.state.arr "r")
  | _ => none

example : result 1 2 3 4 = some (2, [1, 2]) := by decide
example : result 1 2 1 2 = some (0, [0, 0]) := by decide
example : result 1 2 1 4 = some (1, [2, 0]) := by decide
example : result 1 2 3 2 = some (1, [1, 0]) := by decide
example : spec.post (input 1 2 3 4)
    (.ok (((input 1 2 3 4).updArr "r" [1, 2]).updGVar "n" 2)) := by
  simp only [spec]; decide
example : ¬ spec.post (input 1 2 3 4)
    (.ok (((input 1 2 3 4).updArr "r" [1, 0]).updGVar "n" 1)) := by
  simp only [spec]; decide
example : ¬ spec.post (input 1 2 1 2)
    (.ok (((input 1 2 1 2).updArr "r" [1, 0]).updGVar "n" 1)) := by
  simp only [spec]; decide
example : ¬ spec.post (input 1 2 3 4)
    (.ok (((input 1 2 3 4).updArr "r" [2, 1]).updGVar "n" 2)) := by
  simp only [spec]; decide

/-! ## Proof -/

abbrev arg (i : InitialState) (j : Nat) : Int := i.2.getD j 0

def staleReasonsSpec : Contract :=
  .returning (fun i => (i.1.arrs "r").length = 2) fun i v γ' =>
    v = changed (arg i 0) (arg i 1) (arg i 2) (arg i 3) ∧
    (γ'.arrs "r").take v.toNat = owed (arg i 0) (arg i 1) (arg i 2) (arg i 3)

def specs : List (PName × Contract) := [("staleReasons", staleReasonsSpec)]

theorem body_staleReasons :
    ProcWp (specContracts prog.table specs) staleReasonsSpec prog.table "staleReasons" := by
  refine ⟨staleReasons, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [es, er, cs, cr], _ =>
    simp only [staleReasonsSpec, Contract.returning] at hpre
    have hr : ∃ r0 r1, γ.arrs "r" = [r0, r1] := by
      rcases h : γ.arrs "r" with _ | ⟨r0, _ | ⟨r1, _ | ⟨_, _⟩⟩⟩ <;> simp_all
    obtain ⟨r0, r1, hr⟩ := hr
    simp only [staleReasons, staleReasonsSpec]
    -- Split on each guard with `wp_if`; give each store its bounds (`hpre`) in a step
    -- of its own, so that no hint reaches a guard the split has not decided yet.
    wp_steps
    wp_if h1
    · wp_steps
      wp_step [hpre]
      wp_steps
      wp_if h2
      · wp_steps
        wp_step [hpre]
        wp_steps
        simp only [Contract.returning, changed, owed, arg, List.getD_cons_zero,
          List.getD_cons_succ]; wp_eval [hr]; simp_all
      · wp_steps
        simp only [Contract.returning, changed, owed, arg, List.getD_cons_zero,
          List.getD_cons_succ]; wp_eval [hr]; simp_all
    · wp_steps
      wp_if h2
      · wp_steps
        wp_step [hpre]
        wp_steps
        simp only [Contract.returning, changed, owed, arg, List.getD_cons_zero,
          List.getD_cons_succ]; wp_eval [hr]; simp_all
      · wp_steps
        simp only [Contract.returning, changed, owed, arg, List.getD_cons_zero,
          List.getD_cons_succ]; wp_eval [hr]; simp_all

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_staleReasons
  · cases hs

/-! ## The theorem -/

theorem staleReasons_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry _ => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hr := hlen "r"
  simp [prog, findSize, evalExpr] at hr
  simp only [main]
  wp_call
  case pre => first | exact hr | (wp_eval; exact hr) | simpa using hr
  case post =>
    intro n γ₁ ⟨hn, hrs⟩
    wp_steps
    simp only [spec]
    simp only [arg, List.getD_cons_zero, List.getD_cons_succ] at hn hrs
    wp_eval at hn hrs ⊢
    exact ⟨hn, hrs⟩

end Leadline.StaleReasons
