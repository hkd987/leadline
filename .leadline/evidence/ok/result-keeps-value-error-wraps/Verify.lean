/-
Leadline dogfood run: `ok` and `err` in `packages/core/src/result.ts` (copied
unchanged as `result.ts`), against the rule "A result keeps the value or error
it wraps" (pattern: round-trip).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.ResultWrap

open LHL LHL.WP LHL.Interp

/-! ## Encoding

`ok(value)` and `err(error)` each build and return a fresh object literal.
Each argument is any value; neither function inspects it, it only stores the
reference, so a value is one integer per distinct value (identity), and
`value` and `error` are those integers.

The object `ok(value)` returns is the globals `a.*`, the one `err(error)`
returns the globals `b.*`.  An object field is its value: the `ok` field is 1
for `true` and 0 for `false`; `value` and `error` are the stored arguments.
The object's own keys are presence flags: `a.hasValue` and `a.hasError` are 1
when `a` has the key `value` or `error`, and the same for `b`.  An object
literal has exactly the keys it names, so `{ ok: true, value }` has `ok` and
`value` and no `error`, whatever `value` is (even `undefined`).

Neither function is called by the other, and both are straight-line, so each
body is a command; the harness `main` runs `ok(value)`, then `err(error)`. -/

/-- `return { ok: true, value };` -/
def okBody : Cmd :=
  G "a.ok" ::= 1 ;;
  G "a.hasValue" ::= 1 ;;
  G "a.value" ::= G "value" ;;
  G "a.hasError" ::= 0

/-- `return { ok: false, error };` -/
def errBody : Cmd :=
  G "b.ok" ::= 0 ;;
  G "b.hasError" ::= 1 ;;
  G "b.error" ::= G "error" ;;
  G "b.hasValue" ::= 0

def main : Proc where
  params := []
  locals := []
  body := okBody ;; errBody

def prog : Program where
  ints := ["value", "error", "a.ok", "a.hasValue", "a.value", "a.hasError", "b.ok",
    "b.hasError", "b.error", "b.hasValue"]
  arrays := []
  procs := [("main", main)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "A result keeps the value or error it wraps".
`Assumes: the value and the error are any values`.

`pre`: none; `value` and `error` are any integers, that is, any values.
`post`: `ok(value)` returns, without fault, a success (`ok` is `true`) whose
`value` is the very value passed and which has no `error` key; `err(error)`
returns a failure (`ok` is `false`) whose `error` is the very error passed
and which has no `value` key. -/

def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    e.state.gv "a.ok" = 1 ∧ e.state.gv "a.hasValue" = 1 ∧
    e.state.gv "a.value" = σ.gv "value" ∧ e.state.gv "a.hasError" = 0 ∧
    e.state.gv "b.ok" = 0 ∧ e.state.gv "b.hasError" = 1 ∧
    e.state.gv "b.error" = σ.gv "error" ∧ e.state.gv "b.hasValue" = 0

/-! ## Checks against the tests

The rule's scenarios: the value "42" (here 42) wrapped as a success, and the
error "no such file" (here 7) wrapped as a failure.  `post` accepts the
results built from the inputs, and rejects a success that lost its value and
a failure that also has a `value` key. -/

def outNames : List GVar := ["a.ok", "a.hasValue", "a.value", "a.hasError", "b.ok",
  "b.hasError", "b.error", "b.hasValue"]

def input (value error : Int) : State :=
  mkEntry prog (vals [("value", value), ("error", error)]) (arrs [])

/-- The two objects' fields after running `main`; `none` on a fault. -/
def result (value error : Int) : Option (List Int) :=
  match runMain prog 100 (input value error) [] with
  | .done (.ok e, _) => some (outNames.map e.state.gv)
  | _ => none

example : result 42 7 = some [1, 1, 42, 0, 0, 1, 7, 0] := by decide
example : result 0 0 = some [1, 1, 0, 0, 0, 1, 0, 0] := by decide
example : result (-3) 5 = some [1, 1, (-3), 0, 0, 1, 5, 0] := by decide

def final (value error : Int) (out : List Int) : State :=
  (outNames.zip out).foldl (fun σ (g, v) => σ.updGVar g v) (input value error)

example : spec.post (input 42 7) (.ok (final 42 7 [1, 1, 42, 0, 0, 1, 7, 0])) := by
  simp only [spec]; decide
example : ¬ spec.post (input 42 7) (.ok (final 42 7 [1, 1, 0, 0, 0, 1, 7, 0])) := by
  simp only [spec]; decide
example : ¬ spec.post (input 42 7) (.ok (final 42 7 [1, 1, 42, 0, 0, 1, 7, 1])) := by
  simp only [spec]; decide

/-! ## Proof

`main` is straight-line: it runs to its end without fault, and each field
holds what was stored. -/

theorem ok_ok : Holds spec prog := by
  refine holds_of_specs (specs := ([] : List (PName × Contract)))
    (fun _ _ hs => by first | cases hs | simp [specOf] at hs) ⟨_, rfl, fun σ₀ hentry _ => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  simp only [main, okBody, errBody]
  wp_steps
  simp only [spec]
  wp_eval
  all_goals (try and_intros)
  all_goals first | rfl | trivial | omega

end Leadline.ResultWrap
