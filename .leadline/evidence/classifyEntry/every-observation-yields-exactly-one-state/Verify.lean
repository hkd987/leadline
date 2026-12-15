/-
Leadline dogfood run: `classifyEntry` in `packages/core/src/state.ts` (copied
unchanged as `state.ts`), against the rule "Every observation yields exactly
one state" (pattern: total).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.ClassifyEntry

open LHL LHL.WP LHL.Interp

/-! ## Encoding

An `Observation` is a tagged union.  Its fields become integer arguments:

* `kind`: `'rule'` is 0, `'orphan'` is 1.
* `current: Hashes | undefined`: a presence flag `hasCurrent` (1 when
  defined) and the two hashes `curSrc`, `curRule`.
* `entry: Entry | undefined`: a presence flag `hasEntry` and the fields
  `classifyEntry` reads: `entSrc`, `entRule` and `result`.
* `recheck`: `'passed'` 0, `'failed'` 1, `'not-run'` 2.

A hash is a string that is only compared with `!==`, so each distinct string
is a distinct integer.  A `State` is its position in `STATES` (`proved` 0,
`stale` 1, `missing` 2, `refuted` 3, `inconclusive` 4, `recheck-failed` 5,
`orphaned` 6, `unresolved` 7), and `entry.result` (`'proved' | 'refuted' |
'inconclusive'`) is the code of the same string.  Fields an orphan does not
have are arguments the procedure never reads on that path.  Each `if (…)
return` is a `WHEN … RETURN`; the harness `main` stores the result in `st`. -/

def classifyEntry : Proc where
  params := ["kind", "hasCurrent", "curSrc", "curRule", "hasEntry", "entSrc", "entRule",
    "recheck", "result"]
  locals := []
  body :=
    WHEN (V "kind" ==? 1) (RETURN 6) ;;
    WHEN (V "hasCurrent" ==? 0) (RETURN 7) ;;
    WHEN (V "hasEntry" ==? 0) (RETURN 2) ;;
    WHEN (V "entSrc" !=? V "curSrc" ||? V "entRule" !=? V "curRule") (RETURN 1) ;;
    WHEN (V "recheck" ==? 1) (RETURN 5) ;;
    RETURN (V "result")

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "classifyEntry" [G "kind", G "hasCurrent", G "curSrc", G "curRule",
      G "hasEntry", G "entSrc", G "entRule", G "recheck", G "result"] ;;
    G "st" ::= V "t"

def prog : Program where
  ints := ["kind", "hasCurrent", "curSrc", "curRule", "hasEntry", "entSrc", "entRule",
    "recheck", "result", "st"]
  arrays := []
  procs := [("main", main), ("classifyEntry", classifyEntry)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Every observation yields exactly one state".
`Assumes: hashes are compared as opaque strings`; `Assumes: an observation is
a rule with optional current hashes, optional evidence and a re-check result,
or orphaned evidence`.

`pre`: every tag, flag and code is one the types allow (`kind` 0 or 1, the
flags 0 or 1, `recheck` 0 to 2, `result` one of `proved` 0, `refuted` 3,
`inconclusive` 4); the hashes are any integers.  `post`: `classifyEntry`
returns, without fault, exactly one value, and it is a state, `0..7`. -/

def spec : Spec where
  pre := fun σ =>
    (σ.gv "kind" = 0 ∨ σ.gv "kind" = 1) ∧
    (σ.gv "hasCurrent" = 0 ∨ σ.gv "hasCurrent" = 1) ∧
    (σ.gv "hasEntry" = 0 ∨ σ.gv "hasEntry" = 1) ∧
    0 ≤ σ.gv "recheck" ∧ σ.gv "recheck" ≤ 2 ∧
    (σ.gv "result" = 0 ∨ σ.gv "result" = 3 ∨ σ.gv "result" = 4)
  post := fun _ e => 0 ≤ e.state.gv "st" ∧ e.state.gv "st" ≤ 7

/-! ## Checks against the tests

The rule's scenarios: a rule without evidence is missing (2); evidence
recorded before the function changed is stale (1); fresh evidence that fails
the re-check is `recheck-failed` (5).  Also: orphaned evidence (6), an
unresolved rule (7), fresh refuted evidence (3).  `post` accepts a state and
rejects 8. -/

def inNames : List GVar := ["kind", "hasCurrent", "curSrc", "curRule", "hasEntry", "entSrc",
  "entRule", "recheck", "result"]

/-- `xs` gives `[kind, hasCurrent, curSrc, curRule, hasEntry, entSrc, entRule, recheck, result]`. -/
def input (xs : List Int) : State :=
  mkEntry prog (vals (inNames.zip xs)) (arrs [])

def result (xs : List Int) : Option Int :=
  match runMain prog 100 (input xs) [] with
  | .done (.ok e, _) => some (e.state.gv "st")
  | _ => none

example : result [0, 1, 10, 20, 0, 0, 0, 2, 0] = some 2 := by decide
example : result [0, 1, 10, 20, 1, 11, 20, 2, 0] = some 1 := by decide
example : result [0, 1, 10, 20, 1, 10, 20, 1, 0] = some 5 := by decide
example : result [1, 0, 0, 0, 1, 10, 20, 2, 0] = some 6 := by decide
example : result [0, 0, 0, 0, 1, 10, 20, 0, 0] = some 7 := by decide
example : result [0, 1, 10, 20, 1, 10, 20, 0, 3] = some 3 := by decide
example : spec.post (input []) (.ok ((input []).updGVar "st" 7)) := by simp only [spec]; decide
example : ¬ spec.post (input []) (.ok ((input []).updGVar "st" 8)) := by simp only [spec]; decide

/-! ## Proof -/

/-- The argument at position `j`. -/
abbrev arg (i : InitialState) (j : Nat) : Int := i.2.getD j 0

def classifyEntrySpec : Contract :=
  .returning
    (fun i => (arg i 0 = 0 ∨ arg i 0 = 1) ∧ (arg i 1 = 0 ∨ arg i 1 = 1) ∧
      (arg i 4 = 0 ∨ arg i 4 = 1) ∧ 0 ≤ arg i 7 ∧ arg i 7 ≤ 2 ∧
      (arg i 8 = 0 ∨ arg i 8 = 3 ∨ arg i 8 = 4))
    fun i v γ' => γ' = i.1 ∧ 0 ≤ v ∧ v ≤ 7

def specs : List (PName × Contract) := [("classifyEntry", classifyEntrySpec)]

theorem body_classifyEntry :
    ProcWp (specContracts prog.table specs) classifyEntrySpec prog.table "classifyEntry" := by
  refine ⟨classifyEntry, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [k, hc, cs, cr, he, es, er, rc, rs], _ =>
    obtain ⟨hk, hhc, hhe, hrc0, hrc2, hrs⟩ := hpre
    simp only [arg, List.getD_cons_zero, List.getD_cons_succ] at hk hhc hhe hrc0 hrc2 hrs
    simp only [classifyEntry, classifyEntrySpec]
    -- Each `WHEN c (RETURN v) ;; rest`: split on `c`; where it holds, the return leaves
    -- the sequence (`M` is `False`: nothing falls through to `rest`).
    iterate 5
      all_goals (try wp_steps)
      all_goals (try wp_if h)
      all_goals (try (refine WpD.seq (fun _ => False) ?_ (fun _ h => h.elim); refine WpD.retv rfl ?_))
    all_goals (try wp_steps)
    all_goals (try simp only [onOk, Contract.returning])
    all_goals (try wp_eval)
    all_goals (and_intros <;> first | rfl | omega)

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_classifyEntry
  · cases hs

/-! ## The theorem -/

theorem classifyEntry_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  simp only [spec] at hpre
  wp_eval at hpre
  simp only [main]
  wp_call
  case pre => wp_eval; omega
  case post =>
    intro v γ₁ ⟨hγ₁, hv0, hv7⟩
    subst hγ₁
    wp_steps
    simp only [spec]
    wp_eval
    omega

end Leadline.ClassifyEntry
