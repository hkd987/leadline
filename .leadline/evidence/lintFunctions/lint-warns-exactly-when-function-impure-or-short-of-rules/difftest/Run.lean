/-
The native-run check's encoding side for `lintFunctions`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.LintFunctions

open LHL LHL.Interp

/-! ## Encoding

Symbols and function ids are strings compared only for equality (`===`,
`includes`, `Map.get`), so each distinct string is a distinct integer.

* `rules`: `R` rules; rule `r` has the symbol `rs[r]` and its `alsoProves`
  list is `aps[aoff[r] .. aoff[r] + nap[r])` (all the lists laid end to end
  in one array of length `A`).  Only these fields are read.
* `symbols`, the sorted list of the distinct names the rules mention
  (`[...new Set(rules.flatMap((r) => [r.symbol, ...r.alsoProves]))].sort()`),
  is the input array `sym` of length `S`; `pre` says it lists each of those
  names exactly once, in any order (ledger: over, for the order).
* `functions`, a `Map` from symbol to facts: `F` entries; entry `i` has the
  key `fid[i]` and the facts `isAsync[i]` (1 true, 0 false), `nnd[i]` (the
  length of `nondeterminism`) and its imports, `ioff[i]` and `nim[i]`:
  `adapterImport`'s answer for each import is `ans[ioff[i] .. ioff[i] +
  nim[i])` (1: it returns a reason, 0: `undefined`), an arbitrary yes or no
  (ledger: over).  `functions.get(symbol)` is the procedure `lookup`, the
  position of the entry with that key, or -1 for `undefined`.
* `minRulesPerFunction` is the global `min`.

`problems` is the global array `w`: `w[q]` is how many warnings were pushed
for `sym[q]`.  The body of the `for` loop pushes, in order, one warning if
`isAsync`, one per `nondeterminism` entry, one per import `adapterImport`
flags (procedure `adapters` counts them) and one if `count < min`, where
`count` is the procedure `ruleCount` (procedure `includes` is
`r.alsoProves.includes(symbol)`).  `continue` pushes none.  The harness
`main` calls `lintFunctions`. -/

def lookup : Proc where
  params := ["s"]
  locals := ["j", "at"]
  body :=
    "j" ::= 0 ;; "at" ::= 0 - 1 ;;
    WHILE (V "j" <? G "F")
      (WHEN (A "fid" (V "j") ==? V "s") ("at" ::= V "j") ;; "j" ::= V "j" + 1) ;;
    RETURN (V "at")

def includes : Proc where
  params := ["r", "s"]
  locals := ["o", "m", "t", "found"]
  body :=
    "o" ::= A "aoff" (V "r") ;; "m" ::= A "nap" (V "r") ;;
    "t" ::= 0 ;; "found" ::= 0 ;;
    WHILE (V "t" <? V "m")
      (WHEN (A "aps" (V "o" + V "t") ==? V "s") ("found" ::= 1) ;; "t" ::= V "t" + 1) ;;
    RETURN (V "found")

def ruleCount : Proc where
  params := ["s"]
  locals := ["r", "c", "h"]
  body :=
    "r" ::= 0 ;; "c" ::= 0 ;;
    WHILE (V "r" <? G "R")
      (IF (A "rs" (V "r") ==? V "s") ("h" ::= 1) ("h" ::= CALL "includes" [V "r", V "s"]) ;;
        WHEN (V "h" ==? 1) ("c" ::= V "c" + 1) ;;
        "r" ::= V "r" + 1) ;;
    RETURN (V "c")

def adapters : Proc where
  params := ["i"]
  locals := ["o", "m", "t", "c"]
  body :=
    "o" ::= A "ioff" (V "i") ;; "m" ::= A "nim" (V "i") ;;
    "t" ::= 0 ;; "c" ::= 0 ;;
    WHILE (V "t" <? V "m")
      (WHEN (A "ans" (V "o" + V "t") ==? 1) ("c" ::= V "c" + 1) ;; "t" ::= V "t" + 1) ;;
    RETURN (V "c")

def lintFunctions : Proc where
  params := []
  locals := ["q", "s", "i", "n", "k", "c"]
  body :=
    "q" ::= 0 ;;
    WHILE (V "q" <? G "S")
      ("s" ::= A "sym" (V "q") ;;
        "i" ::= CALL "lookup" [V "s"] ;;
        "n" ::= 0 ;;
        WHEN (V "i" >=? 0)
          (WHEN (A "isAsync" (V "i") ==? 1) ("n" ::= V "n" + 1) ;;
            "n" ::= V "n" + A "nnd" (V "i") ;;
            "k" ::= CALL "adapters" [V "i"] ;;
            "n" ::= V "n" + V "k" ;;
            "c" ::= CALL "ruleCount" [V "s"] ;;
            WHEN (V "c" <? G "min") ("n" ::= V "n" + 1)) ;;
        A "w" (V "q") ::= V "n" ;;
        "q" ::= V "q" + 1) ;;
    RETURN 0

def main : Proc where
  params := []
  locals := ["t"]
  body := "t" ::= CALL "lintFunctions" []

def prog : Program where
  ints := ["S", "R", "A", "F", "NA", "min"]
  arrays := [("sym", G "S"), ("rs", G "R"), ("aoff", G "R"), ("nap", G "R"), ("aps", G "A"),
    ("fid", G "F"), ("isAsync", G "F"), ("nnd", G "F"), ("ioff", G "F"), ("nim", G "F"),
    ("ans", G "NA"), ("w", G "S")]
  procs := [("main", main), ("lintFunctions", lintFunctions), ("lookup", lookup),
    ("adapters", adapters), ("ruleCount", ruleCount), ("includes", includes)]
  main := "main"


/-! ## Specification

Rule: "Lint warns about a tagged function exactly when it is async,
nondeterministic, imports an adapter or has too few rules".  `Assumes:
whether an import ties a function to an adapter is a yes or no for each
import`.

A tagged function is one a rule names, as its symbol or in `alsoProves`.
`pre`: sizes are non-negative and each rule's `alsoProves` and each
function's imports lie inside their arrays; `isAsync` and the adapter
answers are 0 or 1, and `nondeterminism` lengths are non-negative; the map's
keys are distinct; `sym` lists every name the rules mention, each once, and
nothing else.  `post`: for every name a rule mentions, if no facts have that
key, lint warns nothing about it; if the facts at position `i` have that key,
lint warns about it exactly when `i` is async, has a nondeterministic read,
has an import flagged as an adapter, or fewer rules name it than `min`. -/

/-- How many of the first `r` rules name `s`: as `symbol`, or in `alsoProves`. -/
def rulesNaming (rs aoff nap aps : List Int) (s : Int) : Nat → Nat
  | 0 => 0
  | r + 1 => rulesNaming rs aoff nap aps s r +
      if rs[r]?.getD 0 = s ∨
          ∃ t : Nat, t < (nap[r]?.getD 0).toNat ∧ aps[(aoff[r]?.getD 0).toNat + t]?.getD 0 = s
        then 1 else 0

/-- Some rule names `s`. -/
abbrev Named (γ : GlobalState) (s : Int) : Prop :=
  (∃ r : Nat, r < (γ.vars "R").toNat ∧ (γ.arrs "rs")[r]?.getD 0 = s) ∨
    ∃ r : Nat, r < (γ.vars "R").toNat ∧ ∃ t : Nat, t < ((γ.arrs "nap")[r]?.getD 0).toNat ∧
      (γ.arrs "aps")[((γ.arrs "aoff")[r]?.getD 0).toNat + t]?.getD 0 = s

/-- `sym` lists `s`. -/
abbrev Listed (γ : GlobalState) (s : Int) : Prop :=
  ∃ q : Nat, q < (γ.vars "S").toNat ∧ (γ.arrs "sym")[q]?.getD 0 = s

/-- The function at position `i`, named `s`, is async, reads something nondeterministic,
imports an adapter, or fewer than `min` rules name it. -/
abbrev Flagged (γ : GlobalState) (i : Nat) (s : Int) : Prop :=
  (γ.arrs "isAsync")[i]?.getD 0 = 1 ∨ 0 < (γ.arrs "nnd")[i]?.getD 0 ∨
    (∃ t : Nat, t < ((γ.arrs "nim")[i]?.getD 0).toNat ∧
      (γ.arrs "ans")[((γ.arrs "ioff")[i]?.getD 0).toNat + t]?.getD 0 = 1) ∨
    (rulesNaming (γ.arrs "rs") (γ.arrs "aoff") (γ.arrs "nap") (γ.arrs "aps") s
      (γ.vars "R").toNat : Int) < γ.vars "min"

/-- Lint warns about `s`: a position of `sym` that holds `s` has a warning in `w`. -/
abbrev Warns (γ : GlobalState) (w : List Int) (s : Int) : Prop :=
  ∃ q : Nat, q < (γ.vars "S").toNat ∧ (γ.arrs "sym")[q]?.getD 0 = s ∧ 0 < w[q]?.getD 0

/-- The rule for the function named `s`. -/
abbrev Checked (γ : GlobalState) (w : List Int) (s : Int) : Prop :=
  ((∀ i : Nat, i < (γ.vars "F").toNat → (γ.arrs "fid")[i]?.getD 0 ≠ s) → ¬ Warns γ w s) ∧
    ∀ i : Nat, i < (γ.vars "F").toNat → (γ.arrs "fid")[i]?.getD 0 = s →
      (Warns γ w s ↔ Flagged γ i s)

def spec : Spec where
  pre := fun σ =>
    0 ≤ σ.gv "S" ∧ 0 ≤ σ.gv "R" ∧ 0 ≤ σ.gv "A" ∧ 0 ≤ σ.gv "F" ∧ 0 ≤ σ.gv "NA" ∧
    (∀ r : Nat, r < (σ.gv "R").toNat →
      0 ≤ (σ.arr "aoff")[r]?.getD 0 ∧ 0 ≤ (σ.arr "nap")[r]?.getD 0 ∧
        (σ.arr "aoff")[r]?.getD 0 + (σ.arr "nap")[r]?.getD 0 ≤ σ.gv "A") ∧
    (∀ i : Nat, i < (σ.gv "F").toNat →
      ((σ.arr "isAsync")[i]?.getD 0 = 0 ∨ (σ.arr "isAsync")[i]?.getD 0 = 1) ∧
        0 ≤ (σ.arr "nnd")[i]?.getD 0 ∧ 0 ≤ (σ.arr "ioff")[i]?.getD 0 ∧
        0 ≤ (σ.arr "nim")[i]?.getD 0 ∧
        (σ.arr "ioff")[i]?.getD 0 + (σ.arr "nim")[i]?.getD 0 ≤ σ.gv "NA") ∧
    (∀ k : Nat, k < (σ.gv "NA").toNat →
      (σ.arr "ans")[k]?.getD 0 = 0 ∨ (σ.arr "ans")[k]?.getD 0 = 1) ∧
    (∀ i : Nat, i < (σ.gv "F").toNat → ∀ j : Nat, j < i →
      (σ.arr "fid")[j]?.getD 0 ≠ (σ.arr "fid")[i]?.getD 0) ∧
    (∀ q : Nat, q < (σ.gv "S").toNat → ∀ p : Nat, p < q →
      (σ.arr "sym")[p]?.getD 0 ≠ (σ.arr "sym")[q]?.getD 0) ∧
    (∀ q : Nat, q < (σ.gv "S").toNat → Named σ.glob ((σ.arr "sym")[q]?.getD 0)) ∧
    (∀ r : Nat, r < (σ.gv "R").toNat → Listed σ.glob ((σ.arr "rs")[r]?.getD 0)) ∧
    (∀ r : Nat, r < (σ.gv "R").toNat → ∀ t : Nat, t < ((σ.arr "nap")[r]?.getD 0).toNat →
      Listed σ.glob ((σ.arr "aps")[((σ.arr "aoff")[r]?.getD 0).toNat + t]?.getD 0))
  post := fun σ e =>
    (∀ r : Nat, r < (σ.gv "R").toNat →
      Checked σ.glob (e.state.arr "w") ((σ.arr "rs")[r]?.getD 0)) ∧
    ∀ r : Nat, r < (σ.gv "R").toNat → ∀ t : Nat, t < ((σ.arr "nap")[r]?.getD 0).toNat →
      Checked σ.glob (e.state.arr "w")
        ((σ.arr "aps")[((σ.arr "aoff")[r]?.getD 0).toNat + t]?.getD 0)

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
set_option synthInstance.maxSize 2048 in
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

/-- `x` inserted into the sorted list `ys`. -/
def ins (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

/-- The distinct names, in increasing order (the code sorts its strings; the order is
taken as input, so any order meets `pre`). -/
def sorted (xs : List Int) : List Int := xs.eraseDups.foldr ins []

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-- One case: `min R rs nap aps F fid isAsync nnd nim ans`; `aoff` and `ioff` are the
running sums of `nap` and `nim`. -/
def runCase (xs : List Int) : String := Id.run do
  let mn := xs.getD 0 0
  let nr := (xs.getD 1 0).toNat
  let rest := xs.drop 2
  let rs := rest.take nr
  let nap := (rest.drop nr).take nr
  let a := (nap.map Int.toNat).sum
  let aps := (rest.drop (2 * nr)).take a
  let rest := rest.drop (2 * nr + a)
  let nf := (rest.getD 0 0).toNat
  let rest := rest.drop 1
  let fid := rest.take nf
  let isAsync := (rest.drop nf).take nf
  let nnd := (rest.drop (2 * nf)).take nf
  let nim := (rest.drop (3 * nf)).take nf
  let na := (nim.map Int.toNat).sum
  let ans := (rest.drop (4 * nf)).take na
  let offs (ls : List Int) : List Int := (ls.foldl (fun (acc : List Int × Int) l =>
    (acc.1 ++ [acc.2], acc.2 + l)) ([], 0)).1
  let sym := sorted (rs ++ aps)
  let gvals : List (GVar × Int) :=
    [("S", sym.length), ("R", nr), ("A", a), ("F", nf), ("NA", na), ("min", mn)]
  let contents : List (GAVar × Array Int) :=
    [("sym", sym.toArray), ("rs", rs.toArray), ("aoff", (offs nap).toArray), ("nap", nap.toArray),
      ("aps", aps.toArray), ("fid", fid.toArray), ("isAsync", isAsync.toArray),
      ("nnd", nnd.toArray), ("ioff", (offs nim).toArray), ("nim", nim.toArray),
      ("ans", ans.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 20000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      let w := e.state.arr "w"
      let cells := (List.range sym.length).map fun q => s!"{sym.getD q 0}:{w.getD q 0}"
      s!"{fmt xs} => [{",".intercalate cells}] | spec: {sp}"
  | .done (.error _, _) => s!"{fmt xs} => FAULT | spec: no final state"
  | _ => s!"{fmt xs} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.LintFunctions
