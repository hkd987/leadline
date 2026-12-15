/-
The native-run check's encoding side for `parseSymbolRef`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter, each case's oracle feeding
`HAVOC "h"`. Not the checked file: `#eval` is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.ParseSymbolRef

open LHL LHL.Interp

/-! ## Encoding

`text` (`Assumes: the reference is any string`) is the global array `t` of its
`n` UTF-16 code units.  `(` is 40, `)` is 41 and `.` is 46; none of them is
half of a surrogate pair, so a code unit equal to one of them is that code
point, and the `u` regexes' `[^()]` is "a code unit other than 40 and 41".

`/^([^()]+?)(?:\(([^()]*)\))?$/u` matches exactly when the text is a head
without parentheses, at least one code unit long, then nothing, or `(`, a
signature without parentheses, and `)` at the very end.  `main` finds `p`, the
first parenthesis (or `n`), and sets the global `m` to 1 exactly when that
holds: `p = n > 0`, or `p > 0`, `t[p]` is `(`, `t[n-1]` is `)` and no
parenthesis lies strictly between.  The head, `match[1]`, is then `t[0..p)`:
the lazy `+?` cannot stop before `p`, since a code unit after a shorter head is
neither `(` nor the end.

`parts` is the rest of the function when the regex matched.  `head.split('.')`
is `np` parts, part `k` being `t[ps[k]..pe[k])`, cut at every `.` of the head.
`path.some(p => !/^[\p{L}_$][\p{L}\p{N}_$]*$/u.test(p))` tests the parts in
order and stops at the first that fails: an empty part fails (the regex needs
a code point), and a non-empty part passes or fails as `HAVOC "h"` says, which
over-approximates the Unicode classes `\p{L}` and `\p{N}`.  `res` is 1 for
`ok`, 0 for `err`.  The signature, `match[2]`, and the error messages are not
encoded: the rule reads only the parts of a parsed reference. -/

def parts : Cmd :=
  G "np" ::= 0 ;; "s" ::= 0 ;; "i" ::= 0 ;;
  WHILE (V "i" <? V "p")
    ("c" ::= A "t" (V "i") ;;
      WHEN (V "c" ==? 46)
        (A "ps" (G "np") ::= V "s" ;; A "pe" (G "np") ::= V "i" ;; G "np" ::= G "np" + 1 ;;
          "s" ::= V "i" + 1) ;;
      "i" ::= V "i" + 1) ;;
  A "ps" (G "np") ::= V "s" ;; A "pe" (G "np") ::= V "p" ;; G "np" ::= G "np" + 1 ;;
  "k" ::= 0 ;; "bad" ::= 0 ;;
  WHILE (V "k" <? G "np" &&? V "bad" ==? 0)
    ("a" ::= A "ps" (V "k") ;; "b" ::= A "pe" (V "k") ;;
      IF (V "a" ==? V "b") ("bad" ::= 1) (HAVOC "h" ;; WHEN (V "h" ==? 0) ("bad" ::= 1)) ;;
      "k" ::= V "k" + 1) ;;
  IF (V "bad" ==? 0) (G "res" ::= 1) (G "res" ::= 0)

def main : Proc where
  params := []
  locals := ["p", "go", "c", "d", "q", "s", "i", "k", "bad", "a", "b", "h"]
  body :=
    "p" ::= 0 ;; "go" ::= 1 ;;
    WHILE (V "p" <? G "n" &&? V "go" ==? 1)
      ("c" ::= A "t" (V "p") ;;
        IF (V "c" ==? 40 ||? V "c" ==? 41) ("go" ::= 0) ("p" ::= V "p" + 1)) ;;
    G "m" ::= 0 ;;
    IF (V "p" ==? G "n") (WHEN (G "n" >? 0) (G "m" ::= 1))
      (WHEN (V "p" >? 0)
        ("c" ::= A "t" (V "p") ;; "d" ::= A "t" (G "n" - 1) ;;
          WHEN (V "c" ==? 40 &&? V "d" ==? 41)
            ("q" ::= V "p" + 1 ;; "go" ::= 1 ;;
              WHILE (V "q" <? G "n" - 1 &&? V "go" ==? 1)
                ("c" ::= A "t" (V "q") ;;
                  IF (V "c" ==? 40 ||? V "c" ==? 41) ("go" ::= 0) ("q" ::= V "q" + 1)) ;;
              WHEN (V "go" ==? 1) (G "m" ::= 1)))) ;;
    IF (G "m" ==? 1) parts (G "res" ::= 0)

def prog : Program where
  ints := ["n", "m", "np", "res"]
  arrays := [("t", G "n"), ("ps", G "n" + 1), ("pe", G "n" + 1)]
  procs := [("main", main)]
  main := "main"

/-! ## Specification

Rule: "Each part of a parsed symbol reference is non-empty and holds no dot or
parenthesis".  `Assumes: the reference is any string`.  The parts are the
elements of `path`, which the rule's scenario calls the parts, apart from the
signature.

`pre`: `n` is at least 0 and every code unit is in `0..65535`.  `post`: when
the function returns `ok` (`res = 1`) there is at least one part, every part is
non-empty, lies in the text and holds no `.`, `(` or `)`; and the parts are the
text up to its end or its first `(`, cut at each `.`: the first starts at 0,
each next one starts just after a `.` that ends the one before, and the last
ends at the end of the text or at a `(`. -/

/-- No `.`, `(` or `)` in `t[a..b)`. -/
def Clean (σ : State) (a b : Int) : Prop :=
  ∀ i : Nat, i < b.toNat → a ≤ i →
    (σ.arr "t").getD i 0 ≠ 46 ∧ (σ.arr "t").getD i 0 ≠ 40 ∧ (σ.arr "t").getD i 0 ≠ 41

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧
    ∀ i : Nat, i < (σ.gv "n").toNat → 0 ≤ (σ.arr "t").getD i 0 ∧ (σ.arr "t").getD i 0 < 65536
  post := fun σ e => e.state.gv "res" = 1 →
    1 ≤ e.state.gv "np" ∧
    (∀ k : Nat, k < (e.state.gv "np").toNat →
      0 ≤ (e.state.arr "ps").getD k 0 ∧
      (e.state.arr "ps").getD k 0 < (e.state.arr "pe").getD k 0 ∧
      (e.state.arr "pe").getD k 0 ≤ σ.gv "n" ∧
      Clean σ ((e.state.arr "ps").getD k 0) ((e.state.arr "pe").getD k 0)) ∧
    (e.state.arr "ps").getD 0 0 = 0 ∧
    (∀ k : Nat, k < (e.state.gv "np").toNat → 0 < k →
      (σ.arr "t").getD ((e.state.arr "pe").getD (k - 1) 0).toNat 0 = 46 ∧
      (e.state.arr "ps").getD k 0 = (e.state.arr "pe").getD (k - 1) 0 + 1) ∧
    ((e.state.arr "pe").getD ((e.state.gv "np").toNat - 1) 0 = σ.gv "n" ∨
      (σ.arr "t").getD ((e.state.arr "pe").getD ((e.state.gv "np").toNat - 1) 0).toNat 0 = 40)

instance (σ : State) (a b : Int) : Decidable (Clean σ a b) := by unfold Clean; exact inferInstance
instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by unfold spec; exact inferInstance

def units (xs : List Int) : String := ",".intercalate (xs.map toString)

/-- One case: the code units, `;`, the oracle. -/
def runCase (line : String) : String :=
  let parts := line.splitOn ";"
  let t := ((parts.headD "").splitOn " ").filterMap String.toInt?
  let hs := ((parts.getD 1 "").splitOn " ").filterMap String.toInt?
  let gvals : List (GVar × Int) := [("n", t.length)]
  let contents : List (GAVar × Array Int) := [("t", t.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 100000 gvals contents hs with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      let st := e.state
      let out :=
        if st.gv "res" = 1 then
          "ok " ++ " / ".intercalate ((List.range (st.gv "np").toNat).map fun k =>
            units ((t.drop ((st.arr "ps").getD k 0).toNat).take
              (((st.arr "pe").getD k 0) - ((st.arr "ps").getD k 0)).toNat))
        else if st.gv "m" = 1 then "err parts" else "err match"
      s!"[{line}] => {out} | spec: {sp}"
  | .done (.error _, _) => s!"[{line}] => FAULT | spec: no final state"
  | _ => s!"[{line}] => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase l)

#eval runAll

end Leadline.ParseSymbolRef
