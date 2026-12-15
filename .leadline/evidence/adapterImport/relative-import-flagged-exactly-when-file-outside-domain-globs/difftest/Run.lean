/-
The native-run check's encoding side for `adapterImport`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.AdapterImport

open LHL LHL.Interp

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

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

def inNames : List GVar := ["lang", "first", "io", "ans"]

/-- One case: `lang first io ans v w`; `v` and `w` choose the native specifier and file. -/
def runCase (xs : List Int) : String :=
  let gvals : List (GVar × Int) := inNames.zip xs
  let contents : List (GAVar × Array Int) := []
  let σ := (entryState prog gvals contents).toState
  match prog.exec 200 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      s!"{fmt xs} => {e.state.gv "r"} {e.state.gv "calls"} | spec: {sp}"
  | .done (.error _, _) => s!"{fmt xs} => FAULT | spec: no final state"
  | _ => s!"{fmt xs} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.AdapterImport
