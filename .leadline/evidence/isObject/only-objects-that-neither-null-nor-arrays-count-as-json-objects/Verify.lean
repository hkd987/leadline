/-
Leadline dogfood run: `isObject` in `packages/core/src/json.ts` (copied
unchanged as `json.ts`), against the rule "Only objects that are neither null
nor arrays count as JSON objects" (pattern: total).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.IsObject

open LHL LHL.WP LHL.Interp

/-! ## Encoding

A JSON value is one of six kinds, and `isObject` reads nothing but its kind,
so the argument is the kind: `null` 0, a boolean 1, a number 2, a string 3,
an array 4, an object 5.  Each test of the `&&` chain is a test on the kind:

* `typeof value === 'object'`: `typeof` gives `'object'` for `null`, an array
  and an object (kinds 0, 4, 5), and `'boolean'`, `'number'` or `'string'`
  for the others;
* `value !== null`: the kind is not 0;
* `!Array.isArray(value)`: the kind is not 4.

None of the tests can fault, so `&&` short-circuiting changes nothing.  The
returned boolean is 1 for `true` and 0 for `false`; the harness `main` stores
it in `res`. -/

def isObject : Proc where
  params := ["kind"]
  locals := []
  body :=
    IF ((V "kind" ==? 0 ||? V "kind" ==? 4 ||? V "kind" ==? 5) &&? V "kind" !=? 0 &&?
        !? (V "kind" ==? 4))
      (RETURN 1)
      (RETURN 0)

def main : Proc where
  params := []
  locals := ["r"]
  body :=
    "r" ::= CALL "isObject" [G "kind"] ;;
    G "res" ::= V "r"

def prog : Program where
  ints := ["kind", "res"]
  arrays := []
  procs := [("main", main), ("isObject", isObject)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Only objects that are neither null nor arrays count as JSON objects".
`Assumes: the value is any JSON value`.

`pre`: the value is a JSON value, of one of the six kinds `0..5`.  `post`:
`isObject` returns, without fault, a boolean, and it is `true` exactly when
the value is an object (kind 5): `null`, booleans, numbers, strings and arrays
all give `false`. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "kind" ∧ σ.gv "kind" ≤ 5
  post := fun σ e =>
    (e.state.gv "res" = 0 ∨ e.state.gv "res" = 1) ∧
    (e.state.gv "res" = 1 → σ.gv "kind" = 5) ∧
    (σ.gv "kind" = 5 → e.state.gv "res" = 1)

/-! ## Checks against the tests

The rule's scenario: `{}` and `{"a": 1}` (objects, 5) give `true`; `null` (0),
`[]` (4), `"text"` (3), `3` (2) and `true` (1) give `false`.  `post` accepts
those results and rejects `true` for an array and `false` for an object. -/

def input (kind : Int) : State := mkEntry prog (vals [("kind", kind)]) (arrs [])

def result (kind : Int) : Option Int :=
  match runMain prog 100 (input kind) [] with
  | .done (.ok e, _) => some (e.state.gv "res")
  | _ => none

example : result 5 = some 1 := by decide
example : result 0 = some 0 := by decide
example : result 4 = some 0 := by decide
example : result 3 = some 0 := by decide
example : result 2 = some 0 := by decide
example : result 1 = some 0 := by decide
example : spec.post (input 5) (.ok ((input 5).updGVar "res" 1)) := by simp only [spec]; decide
example : spec.post (input 4) (.ok ((input 4).updGVar "res" 0)) := by simp only [spec]; decide
example : ¬ spec.post (input 4) (.ok ((input 4).updGVar "res" 1)) := by simp only [spec]; decide
example : ¬ spec.post (input 5) (.ok ((input 5).updGVar "res" 0)) := by simp only [spec]; decide

/-! ## Proof

`isObject`'s contract: globals unchanged, and on a kind `0..5` it returns 1
for an object (5) and 0 otherwise.  The body is one `IF`; each branch
returns. -/

/-- The argument at position `j`. -/
abbrev arg (i : InitialState) (j : Nat) : Int := i.2.getD j 0

def isObjectSpec : Contract :=
  .returning (fun i => 0 ≤ arg i 0 ∧ arg i 0 ≤ 5)
    fun i v γ' => γ' = i.1 ∧ ((v = 1 ∧ arg i 0 = 5) ∨ (v = 0 ∧ arg i 0 ≠ 5))

def specs : List (PName × Contract) := [("isObject", isObjectSpec)]

theorem body_isObject :
    ProcWp (specContracts prog.table specs) isObjectSpec prog.table "isObject" := by
  refine ⟨isObject, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [k], _ =>
    obtain ⟨hk0, hk5⟩ := hpre
    simp only [arg, List.getD_cons_zero] at hk0 hk5
    simp only [isObject, isObjectSpec]
    wp_if h
    all_goals (try wp_steps)
    all_goals (try simp only [Contract.returning, arg, List.getD_cons_zero])
    all_goals (try wp_eval)
    all_goals (try wp_eval at h)
    all_goals (try and_intros)
    all_goals first | rfl | omega

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_isObject
  · cases hs

/-! ## The theorem -/

theorem isObject_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  simp only [spec] at hpre
  wp_eval at hpre
  simp only [main]
  wp_call
  case pre => wp_eval; first | omega | (simp only [arg, List.getD_cons_zero]; omega)
  case post =>
    intro v γ₁ ⟨hγ₁, hv⟩
    subst hγ₁
    try simp only [arg, List.getD_cons_zero] at hv
    wp_steps
    simp only [spec]
    wp_eval
    omega

end Leadline.IsObject
