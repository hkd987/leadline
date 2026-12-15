/-
The native-run check's encoding side for `matchSymbol`: `prog` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.MatchSymbol

open LHL LHL.Interp

/-! ## Encoding

Strings are compared only with `===` (`Assumes: declaration paths and
parameter types are compared as opaque strings`), so each distinct string is
an integer code, and `===` is `==?` on codes.

The `nd` declarations are global arrays in the shape of a table of slices:
declaration `d`'s `qualifiedPath` is `dp[doff[d]..doff[d+1])` and its
`parameterTypes` is `dt[toff[d]..toff[d+1])`.  The reference's `path` is `rp`
(length `rn`); `hasSig` is 1 when `signature` is defined, and the signature is
`rs` (length `sn`).  A declaration is its index `d`.

`endsWith(full, suffix)` is the procedure `ends d`: it returns 0 when the
reference is longer than the path, and otherwise compares
`full[offset + i]`, which is `dp[doff[d] + (len - rn) + i] = dp[doff[d+1] - rn + i]`,
with `rp[i]` for `i` from 0, stopping at the first difference as `every`
does.  `sameSignature(a, b)` is `same d`: lengths first, then `rs[i]` with
`dt[toff[d] + i]`.

`declarations.filter(...)` is the loop of `main` over `i`: `same` is called
only when `ends` gave 1 and the signature is defined, as `&&` and `||` do.
The array `matches` is kept as its length `cnt` and its first element
`first`, which are all the function reads of it: `only` is `matches[0]`,
`undefined` exactly when `cnt = 0` (a declaration is an object, never
`undefined`).  The result is the global `kind`: 0 for `err({ kind: 'none' })`,
2 for `err({ kind: 'ambiguous', ... })`, 1 for `ok(only)` with `res` the
index of `only`.  The candidate ids are not encoded: the rule does not read
them. -/

def ends : Proc where
  params := ["d"]
  locals := ["lo", "hi", "k", "ok"]
  body :=
    "lo" ::= A "doff" (V "d") ;; "hi" ::= A "doff" (V "d" + 1) ;;
    IF (G "rn" >? V "hi" - V "lo") (RETURN 0)
      ("k" ::= 0 ;; "ok" ::= 1 ;;
        WHILE (V "k" <? G "rn" &&? V "ok" ==? 1)
          (IF (A "dp" (V "hi" - G "rn" + V "k") ==? A "rp" (V "k"))
            ("k" ::= V "k" + 1) ("ok" ::= 0)) ;;
        RETURN (V "ok"))

def same : Proc where
  params := ["d"]
  locals := ["lo", "hi", "k", "ok"]
  body :=
    "lo" ::= A "toff" (V "d") ;; "hi" ::= A "toff" (V "d" + 1) ;;
    IF (G "sn" !=? V "hi" - V "lo") (RETURN 0)
      ("k" ::= 0 ;; "ok" ::= 1 ;;
        WHILE (V "k" <? G "sn" &&? V "ok" ==? 1)
          (IF (A "rs" (V "k") ==? A "dt" (V "lo" + V "k"))
            ("k" ::= V "k" + 1) ("ok" ::= 0)) ;;
        RETURN (V "ok"))

def main : Proc where
  params := []
  locals := ["i", "e", "s", "cnt", "first"]
  body :=
    "i" ::= 0 ;; "cnt" ::= 0 ;; "first" ::= 0 ;;
    WHILE (V "i" <? G "nd")
      ("e" ::= CALL "ends" [V "i"] ;;
        WHEN (V "e" ==? 1 &&? G "hasSig" ==? 1) ("s" ::= CALL "same" [V "i"] ;; "e" ::= V "s") ;;
        WHEN (V "e" ==? 1) (WHEN (V "cnt" ==? 0) ("first" ::= V "i") ;; "cnt" ::= V "cnt" + 1) ;;
        "i" ::= V "i" + 1) ;;
    IF (V "cnt" ==? 0) (G "kind" ::= 0)
      (IF (V "cnt" >? 1) (G "kind" ::= 2) (G "kind" ::= 1 ;; G "res" ::= V "first"))

def prog : Program where
  ints := ["nd", "pn", "tn", "rn", "hasSig", "sn", "kind", "res"]
  arrays := [("doff", G "nd" + 1), ("dp", G "pn"), ("toff", G "nd" + 1), ("dt", G "tn"),
    ("rp", G "rn"), ("rs", G "sn")]
  procs := [("main", main), ("ends", ends), ("same", same)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "A reference resolves only when exactly one declaration matches it".
`Assumes: declaration paths and parameter types are compared as opaque strings`.

A declaration `d` matches the reference when its path ends with the
reference's path, string for string (`Ends`), and, when the reference has a
signature, its parameter types are that signature, string for string
(`Same`).

`pre`: the counts are at least 0 and every declaration's two slices lie
inside `dp` and `dt` (the encoding of the arrays of strings).  `post`: the
result is `ok` with a matching declaration exactly when it is the only one
that matches; `none` exactly when none matches; `ambiguous` exactly when two
different declarations match. -/

/-- Declaration `d`'s path ends with the reference's path. -/
def Ends (γ : GlobalState) (d : Nat) : Prop :=
  γ.vars "rn" ≤ (γ.arrs "doff")[d + 1]?.getD 0 - (γ.arrs "doff")[d]?.getD 0 ∧
    ∀ k : Nat, k < (γ.vars "rn").toNat →
      (γ.arrs "dp")[((γ.arrs "doff")[d + 1]?.getD 0 - γ.vars "rn" + k).toNat]?.getD 0 =
        (γ.arrs "rp")[k]?.getD 0

/-- Declaration `d`'s parameter types are the reference's signature. -/
def Same (γ : GlobalState) (d : Nat) : Prop :=
  γ.vars "sn" = (γ.arrs "toff")[d + 1]?.getD 0 - (γ.arrs "toff")[d]?.getD 0 ∧
    ∀ k : Nat, k < (γ.vars "sn").toNat →
      (γ.arrs "rs")[k]?.getD 0 = (γ.arrs "dt")[((γ.arrs "toff")[d]?.getD 0 + k).toNat]?.getD 0

/-- Declaration `d` matches the reference. -/
def Matches (γ : GlobalState) (d : Nat) : Prop :=
  Ends γ d ∧ (γ.vars "hasSig" = 1 → Same γ d)

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "nd" ∧ 0 ≤ σ.gv "rn" ∧ 0 ≤ σ.gv "sn" ∧
    ∀ d : Nat, d < (σ.gv "nd").toNat →
      0 ≤ (σ.arr "doff").getD d 0 ∧ (σ.arr "doff").getD d 0 ≤ (σ.arr "doff").getD (d + 1) 0 ∧
      (σ.arr "doff").getD (d + 1) 0 ≤ σ.gv "pn" ∧
      0 ≤ (σ.arr "toff").getD d 0 ∧ (σ.arr "toff").getD d 0 ≤ (σ.arr "toff").getD (d + 1) 0 ∧
      (σ.arr "toff").getD (d + 1) 0 ≤ σ.gv "tn"
  post := fun σ e =>
    (e.state.gv "kind" = 1 ∧ 0 ≤ e.state.gv "res" ∧ e.state.gv "res" < σ.gv "nd" ∧
      Matches σ.glob (e.state.gv "res").toNat ∧
      ∀ d : Nat, d < (σ.gv "nd").toNat → Matches σ.glob d → d = (e.state.gv "res").toNat) ∨
    (e.state.gv "kind" = 0 ∧ ∀ d : Nat, d < (σ.gv "nd").toNat → ¬ Matches σ.glob d) ∨
    (e.state.gv "kind" = 2 ∧ ∃ d₂ : Nat, d₂ < (σ.gv "nd").toNat ∧
      ∃ d₁ : Nat, d₁ < d₂ ∧ Matches σ.glob d₁ ∧ Matches σ.glob d₂)

instance (γ : GlobalState) (d : Nat) : Decidable (Ends γ d) := by unfold Ends; exact inferInstance
instance (γ : GlobalState) (d : Nat) : Decidable (Same γ d) := by unfold Same; exact inferInstance
instance (γ : GlobalState) (d : Nat) : Decidable (Matches γ d) := by
  unfold Matches; exact inferInstance
instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by unfold spec; exact inferInstance

def offsets (ls : List (List Int)) : List Int :=
  (((ls.map List.length).scanl (fun a b => a + b) (0 : Nat)).map (fun x : Nat => (x : Int)))

/-- `k` declarations from the front of `xs`, each a path and its parameter types. -/
def decls : Nat → List Int → List (List Int × List Int) × List Int
  | 0, xs => ([], xs)
  | k + 1, xs =>
    let pl := (xs.headD 0).toNat
    let p := (xs.drop 1).take pl
    let xs := (xs.drop 1).drop pl
    let tl := (xs.headD 0).toNat
    let t := (xs.drop 1).take tl
    let (rest, xs) := decls k ((xs.drop 1).drop tl)
    ((p, t) :: rest, xs)

/-- One case: the declarations, then the reference's path, then `1` and a signature or `0 0`. -/
def runCase (line : String) : String :=
  let xs := (line.splitOn " ").filterMap String.toInt?
  let (ds, xs) := decls (xs.headD 0).toNat (xs.drop 1)
  let rn := (xs.headD 0).toNat
  let rp := (xs.drop 1).take rn
  let xs := (xs.drop 1).drop rn
  let hasSig := xs.headD 0
  let sn := ((xs.drop 1).headD 0).toNat
  let rs := ((xs.drop 2).take sn)
  let ps := ds.map (·.1)
  let ts := ds.map (·.2)
  let gvals : List (GVar × Int) := [("nd", ds.length), ("pn", ps.flatten.length),
    ("tn", ts.flatten.length), ("rn", rp.length), ("hasSig", hasSig), ("sn", rs.length)]
  let contents : List (GAVar × Array Int) := [("doff", (offsets ps).toArray),
    ("dp", ps.flatten.toArray), ("toff", (offsets ts).toArray), ("dt", ts.flatten.toArray),
    ("rp", rp.toArray), ("rs", rs.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 100000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      let kind := e.state.gv "kind"
      s!"[{line}] => {kind} {if kind = 1 then e.state.gv "res" else -1} | spec: {sp}"
  | .done (.error _, _) => s!"[{line}] => FAULT | spec: no final state"
  | _ => s!"[{line}] => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase l)

#eval runAll

end Leadline.MatchSymbol
