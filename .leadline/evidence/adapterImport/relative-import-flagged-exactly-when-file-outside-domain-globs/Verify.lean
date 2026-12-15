/-
Leadline run: `adapterImport` in `packages/core/src/lint.ts` (copied
unchanged as `lint.ts`), against the rule "A relative import is flagged
exactly when its file is outside the domain globs" (pattern: total).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.AdapterImport

open LHL LHL.WP LHL.Interp

/-! ## Encoding

`language` is `lang`: `'typescript'` 0, `'python'` 1, `'java'` 2; the
`switch` has no default, so any other value falls out of it and the function
returns `undefined`.  `specifier.startsWith('.')` reads the specifier's first
UTF-16 code unit: `first` is that unit (`'.'` is 46), or -1 for the empty
string.

Two answers come from outside the encoding and are arbitrary yes/no inputs
(ledger: over):

* `ans`, what `inDomain` says for the path the code asks about (1 yes, 0
  no).  Which path that is (`resolveRelative` and the extension test for
  TypeScript, `pythonRelative` for Python) is not modelled: the rule holds
  whatever `inDomain` says.  The callback is called once on that branch and
  never elsewhere; the global `calls` counts the calls.
* `io`, what the language's I/O check says for a non-relative specifier
  (`TS_IO` and `TS_IO_PREFIXES`, `PY_IO` on the first dotted part, or
  `JAVA_IO_PREFIXES`; 1 yes, 0 no).  The rule does not concern that branch.

The result is 0 for `undefined`, 1 for ``imports ${specifier}, which is
outside the domain globs``, 2 for ``imports ${specifier}, an I/O module``.
The harness `main` stores it in `r`. -/

def adapterImport : Proc where
  params := ["lang", "first", "io", "ans"]
  locals := []
  body :=
    IF (V "lang" ==? 0)
      (IF (V "first" ==? 46)
        (G "calls" ::= G "calls" + 1 ;; IF (V "ans" ==? 1) (RETURN 0) (RETURN 1))
        (IF (V "io" ==? 1) (RETURN 2) (RETURN 0)))
      (IF (V "lang" ==? 1)
        (IF (V "first" ==? 46)
          (G "calls" ::= G "calls" + 1 ;; IF (V "ans" ==? 1) (RETURN 0) (RETURN 1))
          (IF (V "io" ==? 1) (RETURN 2) (RETURN 0)))
        (IF (V "lang" ==? 2)
          (IF (V "io" ==? 1) (RETURN 2) (RETURN 0))
          (RETURN 0)))

def main : Proc where
  params := []
  locals := ["t"]
  body :=
    "t" ::= CALL "adapterImport" [G "lang", G "first", G "io", G "ans"] ;;
    G "r" ::= V "t"

def prog : Program where
  ints := ["lang", "first", "io", "ans", "calls", "r"]
  arrays := []
  procs := [("main", main), ("adapterImport", adapterImport)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "A relative import is flagged exactly when its file is outside the
domain globs".  `Assumes: a relative import starts with a dot, and Java
imports never do`; `Assumes: the domain globs say yes or no for each path`.

`pre`: `lang` is one of the three languages; a Java specifier does not start
with a dot; the two answers are yes or no.  `post`: for a relative import
(first unit `'.'`), the result is flagged (not `undefined`) exactly when
`inDomain` says no, and when flagged the reason is that the file is outside
the domain globs. -/

def spec : Spec where
  pre := fun σ => (σ.gv "lang" = 0 ∨ σ.gv "lang" = 1 ∨ σ.gv "lang" = 2) ∧
    (σ.gv "lang" = 2 → σ.gv "first" ≠ 46) ∧
    (σ.gv "io" = 0 ∨ σ.gv "io" = 1) ∧ (σ.gv "ans" = 0 ∨ σ.gv "ans" = 1)
  post := fun σ e => σ.gv "first" = 46 →
    ((e.state.gv "r" ≠ 0 ↔ σ.gv "ans" = 0) ∧ (e.state.gv "r" ≠ 0 → e.state.gv "r" = 1))

/-! ## Checks against the tests

The rule's scenario, with the domain the folder `src/domain`: `./money` from
`src/domain/fee.ts` is not flagged (the domain says yes), `../adapters/db`
is flagged (it says no).  Also: a Python relative import outside the domain,
a TypeScript I/O module (`node:fs`, first unit `n` 110), a plain Python
module (`decimal`, `d` 100), a Java I/O import (`java.io.File`, `j` 106), and
a language outside the switch.  `post` accepts the scenario's results and
rejects a relative import flagged while the domain says yes. -/

def inNames : List GVar := ["lang", "first", "io", "ans"]

def input (xs : List Int) : State :=
  mkEntry prog (vals (inNames.zip xs)) (arrs [])

/-- `(r, calls)` after running `main` on `[lang, first, io, ans]`, or `none` on a fault. -/
def result (xs : List Int) : Option (Int × Int) :=
  match runMain prog 100 (input xs) [] with
  | .done (.ok e, _) => some (e.state.gv "r", e.state.gv "calls")
  | _ => none

example : result [0, 46, 0, 1] = some (0, 1) := by decide
example : result [0, 46, 0, 0] = some (1, 1) := by decide
example : result [1, 46, 0, 0] = some (1, 1) := by decide
example : result [0, 110, 1, 0] = some (2, 0) := by decide
example : result [1, 100, 0, 0] = some (0, 0) := by decide
example : result [2, 106, 1, 1] = some (2, 0) := by decide
example : result [3, 46, 1, 0] = some (0, 0) := by decide
example : spec.post (input [0, 46, 0, 0]) (.ok ((input [0, 46, 0, 0]).updGVar "r" 1)) := by
  simp only [spec]; decide
example : ¬ spec.post (input [0, 46, 0, 1]) (.ok ((input [0, 46, 0, 1]).updGVar "r" 1)) := by
  simp only [spec]; decide

/-! ## Proof -/

/-- The argument at position `j`. -/
abbrev arg (i : InitialState) (j : Nat) : Int := i.2.getD j 0

def aiSpec : Contract :=
  .returning
    (fun i => (arg i 0 = 0 ∨ arg i 0 = 1 ∨ arg i 0 = 2) ∧ (arg i 0 = 2 → arg i 1 ≠ 46) ∧
      (arg i 3 = 0 ∨ arg i 3 = 1))
    fun i v _ => arg i 1 = 46 → ((v ≠ 0 ↔ arg i 3 = 0) ∧ (v ≠ 0 → v = 1))

def specs : List (PName × Contract) := [("adapterImport", aiSpec)]

theorem body_adapterImport :
    ProcWp (specContracts prog.table specs) aiSpec prog.table "adapterImport" := by
  refine ⟨adapterImport, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [lang, first, io, ans], _ =>
    obtain ⟨hl, hj, ha⟩ := hpre
    simp only [arg, List.getD_cons_zero, List.getD_cons_succ] at hl hj ha
    simp only [adapterImport, aiSpec]
    -- An `IF` tree with a `RETURN` at each leaf: split on each guard, then check the leaf.
    iterate 4
      all_goals (try wp_steps)
      all_goals (try wp_if h)
    all_goals (try wp_steps)
    all_goals (try simp only [onOk, Contract.returning, arg, List.getD_cons_zero,
      List.getD_cons_succ])
    all_goals (try wp_eval)
    all_goals (first | omega | (intro _; simp only [true_iff, false_iff]; omega))

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_adapterImport
  · cases hs

/-! ## The theorem -/

theorem adapterImport_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  simp only [spec] at hpre
  wp_eval at hpre
  obtain ⟨hl, hj, _, ha⟩ := hpre
  simp only [main]
  wp_call
  case pre =>
    simp only [arg, List.getD_cons_zero, List.getD_cons_succ]
    try wp_eval
    exact ⟨hl, hj, ha⟩
  case post =>
    intro v γ₁ hv
    simp only [arg, List.getD_cons_zero, List.getD_cons_succ] at hv
    wp_steps
    simp only [spec]
    wp_eval
    exact hv

end Leadline.AdapterImport
