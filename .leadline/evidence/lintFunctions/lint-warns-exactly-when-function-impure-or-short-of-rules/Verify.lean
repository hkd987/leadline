/-
Leadline run: `lintFunctions` in `packages/core/src/lint.ts` (copied
unchanged as `lint.ts`), against the rule "Lint warns about a tagged function
exactly when it is async, nondeterministic, imports an adapter or has too few
rules" (pattern: total).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.LintFunctions

open LHL LHL.WP LHL.Interp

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

example : checkProgram prog = true := by decide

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

/-! ## Checks against the tests

The rule's scenario: the tagged function `fee` (1) is async and has 1 rule,
with at least 2 asked for: two warnings (async, too few rules).  The unit
tests: rules `f` (1), `g` (2) also proving `f`, and `missing` (3); `f` is
async, reads `Date.now` and imports `node:fs` (flagged) and `./ok.ts` (not),
`g` is pure, and 2 rules are asked for: `f` gets 3 warnings (it has 2
rules), `g` 1 (it has 1 rule), `missing` none (no facts).  A pure function
with enough rules gets none; two rules for `f` with 3 asked for give one.
`post` accepts the scenario's result and rejects one without warnings. -/

def inNames : List GVar := ["S", "R", "A", "F", "NA", "min"]

/-- The input: `sym`, rules `(rs, aoff, nap)` and `aps`, functions
`(fid, isAsync, nnd, ioff, nim)` and `ans`, and `min`. -/
def input (sym rs aoff nap aps fid isAsync nnd ioff nim ans : List Int) (min : Int) : State :=
  mkEntry prog
    (vals (inNames.zip [sym.length, rs.length, aps.length, fid.length, ans.length, min]))
    (arrs [("sym", sym), ("rs", rs), ("aoff", aoff), ("nap", nap), ("aps", aps), ("fid", fid),
      ("isAsync", isAsync), ("nnd", nnd), ("ioff", ioff), ("nim", nim), ("ans", ans)])

/-- `w` after running `main`, or `none` on a fault. -/
def result (sym rs aoff nap aps fid isAsync nnd ioff nim ans : List Int) (min : Int) :
    Option (List Int) :=
  match runMain prog 2000 (input sym rs aoff nap aps fid isAsync nnd ioff nim ans min) [] with
  | .done (.ok e, _) => some (e.state.arr "w")
  | _ => none

example : result [1] [1] [0] [0] [] [1] [1] [0] [0] [0] [] 2 = some [2] := by decide
example : result [1, 2, 3] [1, 2, 3] [0, 0, 1] [0, 1, 0] [1] [1, 2] [1, 0] [1, 0] [0, 2] [2, 0]
    [1, 0] 2 = some [3, 1, 0] := by decide
example : result [1] [1] [0] [0] [] [1] [0] [0] [0] [0] [] 1 = some [0] := by decide
example : result [1] [1, 1] [0, 0] [0, 0] [] [1] [0] [0] [0] [0] [] 3 = some [1] := by decide

set_option synthInstance.maxSize 2048 in
example : spec.post (input [1] [1] [0] [0] [] [1] [1] [0] [0] [0] [] 2)
    (.ok ((input [1] [1] [0] [0] [] [1] [1] [0] [0] [0] [] 2).updArr "w" [2])) := by
  simp only [spec]; decide
set_option synthInstance.maxSize 2048 in
example : ¬ spec.post (input [1] [1] [0] [0] [] [1] [1] [0] [0] [0] [] 2)
    (.ok ((input [1] [1] [0] [0] [] [1] [1] [0] [0] [0] [] 2).updArr "w" [0])) := by
  simp only [spec]; decide

/-! ## Proof -/

/-- What lint stores for the name `s`: no facts have that key and no warning, or the
facts at `i` do and a warning exactly when they are flagged. -/
def DoneV (γ : GlobalState) (s v : Int) : Prop :=
  (v = 0 ∧ ∀ j : Nat, j < (γ.vars "F").toNat → (γ.arrs "fid")[j]?.getD 0 ≠ s) ∨
    ∃ i : Nat, i < (γ.vars "F").toNat ∧ (γ.arrs "fid")[i]?.getD 0 = s ∧ 0 ≤ v ∧
      (0 < v ↔ Flagged γ i s)

/-- The rules' arrays are as long as `R` and `A` say, and each `alsoProves` list lies
inside `aps`. -/
def RulesOk (γ : GlobalState) : Prop :=
  0 ≤ γ.vars "R" ∧ (γ.arrs "rs").length = (γ.vars "R").toNat ∧
    (γ.arrs "aoff").length = (γ.vars "R").toNat ∧ (γ.arrs "nap").length = (γ.vars "R").toNat ∧
    0 ≤ γ.vars "A" ∧ (γ.arrs "aps").length = (γ.vars "A").toNat ∧
    ∀ r : Nat, r < (γ.vars "R").toNat →
      0 ≤ (γ.arrs "aoff")[r]?.getD 0 ∧ 0 ≤ (γ.arrs "nap")[r]?.getD 0 ∧
        (γ.arrs "aoff")[r]?.getD 0 + (γ.arrs "nap")[r]?.getD 0 ≤ γ.vars "A"

/-- The functions' arrays are as long as `F` and `NA` say, and each import list lies
inside `ans`. -/
def FunsOk (γ : GlobalState) : Prop :=
  0 ≤ γ.vars "F" ∧ (γ.arrs "fid").length = (γ.vars "F").toNat ∧
    (γ.arrs "isAsync").length = (γ.vars "F").toNat ∧ (γ.arrs "nnd").length = (γ.vars "F").toNat ∧
    (γ.arrs "ioff").length = (γ.vars "F").toNat ∧ (γ.arrs "nim").length = (γ.vars "F").toNat ∧
    0 ≤ γ.vars "NA" ∧ (γ.arrs "ans").length = (γ.vars "NA").toNat ∧
    ∀ i : Nat, i < (γ.vars "F").toNat →
      0 ≤ (γ.arrs "nnd")[i]?.getD 0 ∧ 0 ≤ (γ.arrs "ioff")[i]?.getD 0 ∧
        0 ≤ (γ.arrs "nim")[i]?.getD 0 ∧
        (γ.arrs "ioff")[i]?.getD 0 + (γ.arrs "nim")[i]?.getD 0 ≤ γ.vars "NA"

/-- `a` is -1 and no key in `fid[0..j)` is `s`, or `fid[a] = s` with `0 ≤ a < j`. -/
@[irreducible] def Look (fid : List Int) (s j a : Int) : Prop :=
  (a = -1 ∧ ∀ q : Nat, q < j.toNat → fid[q]?.getD 0 ≠ s) ∨
    (0 ≤ a ∧ a < j ∧ fid[a.toNat]?.getD 0 = s)

/-- `f` says whether `s` is among `xs[o .. o + t)`. -/
@[irreducible] def Has (xs : List Int) (o : Nat) (s t f : Int) : Prop :=
  (f = 0 ∨ f = 1) ∧ (f = 1 ↔ ∃ q : Nat, q < t.toNat ∧ xs[o + q]?.getD 0 = s)

/-- `c ≥ 0` and `c > 0` exactly when some entry of `xs[o .. o + t)` is 1. -/
@[irreducible] def Pos (xs : List Int) (o : Nat) (t c : Int) : Prop :=
  0 ≤ c ∧ (0 < c ↔ ∃ q : Nat, q < t.toNat ∧ xs[o + q]?.getD 0 = 1)

/-- Rule `r` names `s`. -/
abbrev RuleNames (rs aoff nap aps : List Int) (s : Int) (r : Nat) : Prop :=
  rs[r]?.getD 0 = s ∨
    ∃ t : Nat, t < (nap[r]?.getD 0).toNat ∧ aps[(aoff[r]?.getD 0).toNat + t]?.getD 0 = s

theorem look_init (fid : List Int) (s : Int) : Look fid s 0 (-1) := by
  unfold Look
  exact Or.inl ⟨rfl, fun q hq => by simp at hq⟩

theorem look_hit (fid : List Int) (s j : Int) (hj : 0 ≤ j) (h : fid[j.toNat]?.getD 0 = s) :
    Look fid s (j + 1) j := by
  unfold Look
  exact Or.inr ⟨hj, by omega, h⟩

theorem look_miss (fid : List Int) (s j a : Int) (hj : 0 ≤ j) (h : ¬ fid[j.toNat]?.getD 0 = s)
    (hl : Look fid s j a) : Look fid s (j + 1) a := by
  unfold Look at hl ⊢
  rcases hl with ⟨ha, hn⟩ | ⟨h0, hlt, hv⟩
  · refine Or.inl ⟨ha, fun q hq => ?_⟩
    by_cases e : q = j.toNat
    · subst e; exact h
    · exact hn q (by omega)
  · exact Or.inr ⟨h0, by omega, hv⟩

theorem has_init (xs : List Int) (o : Nat) (s : Int) : Has xs o s 0 0 := by
  unfold Has
  exact ⟨Or.inl rfl, ⟨fun h => by omega, fun ⟨q, hq, _⟩ => by simp at hq⟩⟩

theorem has_hit (xs : List Int) (o : Nat) (s t : Int) (ht : 0 ≤ t)
    (h : xs[o + t.toNat]?.getD 0 = s) : Has xs o s (t + 1) 1 := by
  unfold Has
  exact ⟨Or.inr rfl, ⟨fun _ => ⟨t.toNat, by omega, h⟩, fun _ => rfl⟩⟩

theorem has_miss (xs : List Int) (o : Nat) (s t f : Int) (ht : 0 ≤ t)
    (h : ¬ xs[o + t.toNat]?.getD 0 = s) (hf : Has xs o s t f) : Has xs o s (t + 1) f := by
  unfold Has at hf ⊢
  obtain ⟨h01, hiff⟩ := hf
  refine ⟨h01, ?_⟩
  rw [hiff]
  constructor
  · rintro ⟨q, hq, hv⟩; exact ⟨q, by omega, hv⟩
  · rintro ⟨q, hq, hv⟩
    by_cases e : q = t.toNat
    · subst e; exact absurd hv h
    · exact ⟨q, by omega, hv⟩

theorem pos_init (xs : List Int) (o : Nat) : Pos xs o 0 0 := by
  unfold Pos
  exact ⟨by omega, ⟨fun h => by omega, fun ⟨q, hq, _⟩ => by simp at hq⟩⟩

theorem pos_hit (xs : List Int) (o : Nat) (t c : Int) (ht : 0 ≤ t)
    (h : xs[o + t.toNat]?.getD 0 = 1) (hp : Pos xs o t c) : Pos xs o (t + 1) (c + 1) := by
  unfold Pos at hp ⊢
  obtain ⟨hc, _⟩ := hp
  exact ⟨by omega, fun _ => ⟨t.toNat, by omega, h⟩, fun _ => by omega⟩

theorem pos_miss (xs : List Int) (o : Nat) (t c : Int) (ht : 0 ≤ t)
    (h : ¬ xs[o + t.toNat]?.getD 0 = 1) (hp : Pos xs o t c) : Pos xs o (t + 1) c := by
  unfold Pos at hp ⊢
  obtain ⟨hc, hiff⟩ := hp
  refine ⟨hc, ?_⟩
  rw [hiff]
  constructor
  · rintro ⟨q, hq, hv⟩; exact ⟨q, by omega, hv⟩
  · rintro ⟨q, hq, hv⟩
    by_cases e : q = t.toNat
    · subst e; exact absurd hv h
    · exact ⟨q, by omega, hv⟩

theorem rn_yes (rs aoff nap aps : List Int) (s : Int) (r : Nat)
    (h : RuleNames rs aoff nap aps s r) :
    rulesNaming rs aoff nap aps s (r + 1) = rulesNaming rs aoff nap aps s r + 1 := by
  simp only [rulesNaming]
  split
  · rfl
  · next hn => exact absurd h hn

theorem rn_no (rs aoff nap aps : List Int) (s : Int) (r : Nat)
    (h : ¬ RuleNames rs aoff nap aps s r) :
    rulesNaming rs aoff nap aps s (r + 1) = rulesNaming rs aoff nap aps s r := by
  simp only [rulesNaming]
  split
  · next hy => exact absurd hy h
  · rfl

theorem toNat_succ (r : Int) (h : 0 ≤ r) : (r + 1).toNat = r.toNat + 1 := by omega

theorem cast_succ (x : Nat) : ((x + 1 : Nat) : Int) = (x : Int) + 1 := by omega

theorem done_of (γ : GlobalState) (i : Nat) (s n a k c e : Int)
    (hi : i < (γ.vars "F").toNat) (hf : (γ.arrs "fid")[i]?.getD 0 = s)
    (ha0 : 0 ≤ a) (ha : 0 < a ↔ (γ.arrs "isAsync")[i]?.getD 0 = 1)
    (hd : 0 ≤ (γ.arrs "nnd")[i]?.getD 0)
    (hk : Pos (γ.arrs "ans") ((γ.arrs "ioff")[i]?.getD 0).toNat ((γ.arrs "nim")[i]?.getD 0) k)
    (hc : c = (rulesNaming (γ.arrs "rs") (γ.arrs "aoff") (γ.arrs "nap") (γ.arrs "aps") s
      (γ.vars "R").toNat : Int))
    (he0 : 0 ≤ e) (he : 0 < e ↔ c < γ.vars "min")
    (hn : n = a + (γ.arrs "nnd")[i]?.getD 0 + k + e) : DoneV γ s n := by
  unfold Pos at hk
  obtain ⟨hk0, hk⟩ := hk
  refine Or.inr ⟨i, hi, hf, by omega, ?_⟩
  unfold Flagged
  rw [← ha, ← hk, ← hc, ← he]
  omega

theorem checked_all (γ : GlobalState) (w : List Int)
    (hfidd : ∀ i : Nat, i < (γ.vars "F").toNat → ∀ j : Nat, j < i →
      (γ.arrs "fid")[j]?.getD 0 ≠ (γ.arrs "fid")[i]?.getD 0)
    (hsymd : ∀ q : Nat, q < (γ.vars "S").toNat → ∀ p : Nat, p < q →
      (γ.arrs "sym")[p]?.getD 0 ≠ (γ.arrs "sym")[q]?.getD 0)
    (hdone : ∀ q : Nat, q < (γ.vars "S").toNat →
      DoneV γ ((γ.arrs "sym")[q]?.getD 0) (w[q]?.getD 0))
    (s : Int) (hl : Listed γ s) : Checked γ w s := by
  obtain ⟨q, hq, hsq⟩ := hl
  have hd := hdone q hq
  rw [hsq] at hd
  unfold DoneV at hd
  refine ⟨fun hnone hW => ?_, fun i hi hfi => ?_⟩
  · obtain ⟨q', hq', hs', hw'⟩ := hW
    have hd' := hdone q' hq'
    rw [hs'] at hd'
    unfold DoneV at hd'
    rcases hd' with ⟨h0, _⟩ | ⟨i, hi, hfi, _, _⟩
    · omega
    · exact hnone i hi hfi
  · rcases hd with ⟨_, hn⟩ | ⟨i', hi', hfi', _, hiff⟩
    · exact absurd hfi (hn i hi)
    · have hii : i' = i := by
        apply Classical.byContradiction
        intro hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact hfidd i hi i' h (by rw [hfi, hfi'])
        · exact hfidd i' hi' i h (by rw [hfi, hfi'])
      subst hii
      constructor
      · rintro ⟨q', hq', hs', hw'⟩
        have hqq : q' = q := by
          apply Classical.byContradiction
          intro hne
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · exact hsymd q hq q' h (by rw [hs', hsq])
          · exact hsymd q' hq' q h (by rw [hs', hsq])
        subst hqq
        exact hiff.mp hw'
      · intro hf
        exact ⟨q, hq, hsq, hiff.mpr hf⟩

theorem glob_w (γ : GlobalState) : γ = ⟨γ.vars, upd γ.arrs "w" (γ.arrs "w")⟩ := by
  cases γ with
  | mk vs as =>
    simp only [GlobalState.mk.injEq, true_and]
    funext x
    by_cases h : x = "w" <;> simp [upd, h]

theorem rulesOk_w (γ : GlobalState) (W : List Int) (h : RulesOk γ) :
    RulesOk ⟨γ.vars, upd γ.arrs "w" W⟩ := by
  unfold RulesOk at h ⊢
  simpa [upd] using h

theorem funsOk_w (γ : GlobalState) (W : List Int) (h : FunsOk γ) :
    FunsOk ⟨γ.vars, upd γ.arrs "w" W⟩ := by
  unfold FunsOk at h ⊢
  simpa [upd] using h

def lookupSpec : Contract :=
  .returning (fun i => 0 ≤ i.1.vars "F" ∧ (i.1.arrs "fid").length = (i.1.vars "F").toNat)
    fun i v γ' => γ' = i.1 ∧ Look (i.1.arrs "fid") (i.2.headD 0) (i.1.vars "F") v

def includesSpec : Contract :=
  .returning (fun i => RulesOk i.1 ∧ 0 ≤ i.2.headD 0 ∧ i.2.headD 0 < i.1.vars "R")
    fun i v γ' => γ' = i.1 ∧
      Has (i.1.arrs "aps") ((i.1.arrs "aoff")[(i.2.headD 0).toNat]?.getD 0).toNat
        (i.2.tail.headD 0) ((i.1.arrs "nap")[(i.2.headD 0).toNat]?.getD 0) v

def ruleCountSpec : Contract :=
  .returning (fun i => RulesOk i.1)
    fun i v γ' => γ' = i.1 ∧
      v = (rulesNaming (i.1.arrs "rs") (i.1.arrs "aoff") (i.1.arrs "nap") (i.1.arrs "aps")
        (i.2.headD 0) (i.1.vars "R").toNat : Int)

def adaptersSpec : Contract :=
  .returning (fun i => FunsOk i.1 ∧ 0 ≤ i.2.headD 0 ∧ i.2.headD 0 < i.1.vars "F")
    fun i v γ' => γ' = i.1 ∧
      Pos (i.1.arrs "ans") ((i.1.arrs "ioff")[(i.2.headD 0).toNat]?.getD 0).toNat
        ((i.1.arrs "nim")[(i.2.headD 0).toNat]?.getD 0) v

def lfSpec : Contract :=
  .returning
    (fun i => RulesOk i.1 ∧ FunsOk i.1 ∧ 0 ≤ i.1.vars "S" ∧
      (i.1.arrs "sym").length = (i.1.vars "S").toNat ∧
      (i.1.arrs "w").length = (i.1.vars "S").toNat)
    fun i _ γ' => ∀ q : Nat, q < (i.1.vars "S").toNat →
      DoneV i.1 ((i.1.arrs "sym")[q]?.getD 0) ((γ'.arrs "w")[q]?.getD 0)

def specs : List (PName × Contract) :=
  [("lintFunctions", lfSpec), ("lookup", lookupSpec), ("adapters", adaptersSpec),
    ("ruleCount", ruleCountSpec), ("includes", includesSpec)]

/-- The scan of `fid` for `s`. -/
def invLook (γ : GlobalState) (s : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "s" = s ∧ 0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ γ.vars "F" ∧
    Look (γ.arrs "fid") s (τ.lv "j") (τ.lv "at")

theorem body_lookup : ProcWp (specContracts prog.table specs) lookupSpec prog.table "lookup" := by
  refine ⟨lookup, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [s], _ =>
    obtain ⟨hF, hfid⟩ := hpre
    dsimp only at hF hfid
    simp only [lookup, lookupSpec]
    wp_steps
    wp_while invLook γ s
    case init =>
      simp only [invLook]; wp_eval
      exact ⟨hF, look_init _ _⟩
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨γ', l⟩ ⟨hgl, hs, hj0, hjF, hl⟩ hg
      obtain rfl : γ = γ' := hgl.symm
      wp_eval at hg hs hj0 hjF
      have hb : (l "j").toNat < (γ.arrs "fid").length := by omega
      wp_if h
      · wp_steps
        wp_eval [invLook]
        exact ⟨hs, by omega, by omega, look_hit _ _ _ hj0 (by rw [← hs]; exact h.2)⟩
      · wp_steps
        wp_eval [invLook]
        exact ⟨hs, by omega, by omega, look_miss _ _ _ _ hj0 (by rw [← hs]; exact h.2) hl⟩
      · omega
    case exit =>
      rintro ⟨γ', l⟩ ⟨hgl, hs, hj0, hjF, hl⟩ hg
      obtain rfl : γ = γ' := hgl.symm
      wp_eval at hg hs hj0 hjF
      wp_steps
      try simp only [Contract.returning]
      wp_eval
      change Look _ _ (l "j") (l "at") at hl
      rw [show l "j" = γ.vars "F" by omega] at hl
      exact hl

/-- The scan of rule `r`'s `alsoProves` list for `s`. -/
def invInc (γ : GlobalState) (r s : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "s" = s ∧ τ.lv "o" = (γ.arrs "aoff")[r.toNat]?.getD 0 ∧
    τ.lv "m" = (γ.arrs "nap")[r.toNat]?.getD 0 ∧ 0 ≤ τ.lv "t" ∧ τ.lv "t" ≤ τ.lv "m" ∧
    Has (γ.arrs "aps") ((γ.arrs "aoff")[r.toNat]?.getD 0).toNat s (τ.lv "t") (τ.lv "found")

theorem body_includes :
    ProcWp (specContracts prog.table specs) includesSpec prog.table "includes" := by
  refine ⟨includes, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [r, s], _ =>
    obtain ⟨hR, hr0, hrR⟩ := hpre
    dsimp only at hR hr0 hrR
    simp only [List.headD_cons] at hr0 hrR
    unfold RulesOk at hR
    obtain ⟨hR0, hrs, haoff, hnap, hA0, haps, hrr⟩ := hR
    obtain ⟨ho0, hm0, hom⟩ := hrr r.toNat (by omega)
    simp only [includes, includesSpec]
    have hb1 : r.toNat < (γ.arrs "aoff").length := by omega
    have hb2 : r.toNat < (γ.arrs "nap").length := by omega
    wp_steps [hb1, hb2]
    wp_while invInc γ r s
    case init =>
      simp only [invInc]; wp_eval
      exact ⟨hm0, has_init _ _ _⟩
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨γ', l⟩ ⟨hgl, hs, ho, hm, ht0, htm, hh⟩ hg
      obtain rfl : γ = γ' := hgl.symm
      wp_eval at hg hs ho hm ht0 htm
      have hb : (l "o" + l "t").toNat < (γ.arrs "aps").length := by omega
      wp_if h
      · wp_steps
        wp_eval [invInc]
        refine ⟨hs, ho, hm, by omega, by omega, has_hit _ _ _ _ ht0 ?_⟩
        rw [← hs, ← ho, show (l "o").toNat + (l "t").toNat = (l "o" + l "t").toNat by omega]
        exact h.2
      · wp_steps
        wp_eval [invInc]
        refine ⟨hs, ho, hm, by omega, by omega, has_miss _ _ _ _ _ ht0 ?_ hh⟩
        rw [← hs, ← ho, show (l "o").toNat + (l "t").toNat = (l "o" + l "t").toNat by omega]
        exact h.2
      · omega
    case exit =>
      rintro ⟨γ', l⟩ ⟨hgl, hs, ho, hm, ht0, htm, hh⟩ hg
      obtain rfl : γ = γ' := hgl.symm
      wp_eval at hg hs ho hm ht0 htm
      wp_steps
      try simp only [Contract.returning]
      wp_eval
      change Has _ _ _ (l "t") (l "found") at hh
      rw [show l "t" = (γ.arrs "nap")[r.toNat]?.getD 0 by omega] at hh
      exact hh

/-- The count of rules naming `s` among the first `r`. -/
def invRC (γ : GlobalState) (s : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "s" = s ∧ 0 ≤ τ.lv "r" ∧ τ.lv "r" ≤ γ.vars "R" ∧
    τ.lv "c" = (rulesNaming (γ.arrs "rs") (γ.arrs "aoff") (γ.arrs "nap") (γ.arrs "aps") s
      (τ.lv "r").toNat : Int)

theorem body_ruleCount :
    ProcWp (specContracts prog.table specs) ruleCountSpec prog.table "ruleCount" := by
  refine ⟨ruleCount, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [s], _ =>
    have hRok : RulesOk γ := hpre
    have hR := hRok
    unfold RulesOk at hR
    obtain ⟨hR0, hrs, haoff, hnap, hA0, haps, hrr⟩ := hR
    simp only [ruleCount, ruleCountSpec]
    wp_steps
    wp_while invRC γ s
    case init =>
      simp only [invRC]; wp_eval
      exact ⟨hR0, by simp [rulesNaming]⟩
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨γ', l⟩ ⟨hgl, hs, hr0, hrR, hc⟩ hg
      obtain rfl : γ = γ' := hgl.symm
      wp_eval at hg hs hr0 hrR hc
      have hb : (l "r").toNat < (γ.arrs "rs").length := by omega
      wp_if h
      · have hcond : RuleNames (γ.arrs "rs") (γ.arrs "aoff") (γ.arrs "nap") (γ.arrs "aps") s
            (l "r").toNat := Or.inl (by rw [← hs]; exact h.2)
        wp_steps
        try wp_if hh1
        try wp_steps
        wp_eval [invRC]
        refine ⟨hs, by omega, by omega, ?_⟩
        rw [toNat_succ _ hr0, rn_yes _ _ _ _ _ _ hcond, hc, cast_succ]
      · wp_call
        case pre => wp_eval; exact ⟨hRok, hr0, by omega⟩
        case post =>
          intro v g2 ⟨hg2, hh⟩
          obtain rfl : γ = g2 := hg2.symm
          wp_eval at hh
          unfold Has at hh
          obtain ⟨hv01, hviff⟩ := hh
          wp_if h2
          · have hcond : RuleNames (γ.arrs "rs") (γ.arrs "aoff") (γ.arrs "nap") (γ.arrs "aps") s
                (l "r").toNat := Or.inr (by rw [← hs]; exact hviff.mp (by first | exact h2 | omega))
            wp_steps
            wp_eval [invRC]
            refine ⟨hs, by omega, by omega, ?_⟩
            rw [toNat_succ _ hr0, rn_yes _ _ _ _ _ _ hcond, hc, cast_succ]
          · have hcond : ¬ RuleNames (γ.arrs "rs") (γ.arrs "aoff") (γ.arrs "nap") (γ.arrs "aps") s
                (l "r").toNat := by
              rintro (hx | hx)
              · exact h.2 (by rw [hs]; exact hx)
              · have := hviff.mpr (by rw [hs]; exact hx)
                first | exact absurd this h2 | omega
            wp_steps
            wp_eval [invRC]
            refine ⟨hs, by omega, by omega, ?_⟩
            rw [toNat_succ _ hr0, rn_no _ _ _ _ _ _ hcond]
            exact hc
      · omega
    case exit =>
      rintro ⟨γ', l⟩ ⟨hgl, hs, hr0, hrR, hc⟩ hg
      obtain rfl : γ = γ' := hgl.symm
      wp_eval at hg hs hr0 hrR hc
      wp_steps
      try simp only [Contract.returning]
      wp_eval
      rw [show l "r" = γ.vars "R" by omega] at hc
      exact hc

/-- The count of flagged imports among the first `t`. -/
def invAd (γ : GlobalState) (i : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "o" = (γ.arrs "ioff")[i.toNat]?.getD 0 ∧
    τ.lv "m" = (γ.arrs "nim")[i.toNat]?.getD 0 ∧ 0 ≤ τ.lv "t" ∧ τ.lv "t" ≤ τ.lv "m" ∧
    Pos (γ.arrs "ans") ((γ.arrs "ioff")[i.toNat]?.getD 0).toNat (τ.lv "t") (τ.lv "c")

theorem body_adapters :
    ProcWp (specContracts prog.table specs) adaptersSpec prog.table "adapters" := by
  refine ⟨adapters, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [i], _ =>
    obtain ⟨hF, hi0, hiF⟩ := hpre
    dsimp only at hF hi0 hiF
    simp only [List.headD_cons] at hi0 hiF
    unfold FunsOk at hF
    obtain ⟨hF0, hfid, hisA, hnnd, hioff, hnim, hNA0, hans, hff⟩ := hF
    obtain ⟨_, ho0, hm0, hom⟩ := hff i.toNat (by omega)
    simp only [adapters, adaptersSpec]
    have hb1 : i.toNat < (γ.arrs "ioff").length := by omega
    have hb2 : i.toNat < (γ.arrs "nim").length := by omega
    wp_steps [hb1, hb2]
    wp_while invAd γ i
    case init =>
      simp only [invAd]; wp_eval
      exact ⟨hm0, pos_init _ _⟩
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨γ', l⟩ ⟨hgl, ho, hm, ht0, htm, hp⟩ hg
      obtain rfl : γ = γ' := hgl.symm
      wp_eval at hg ho hm ht0 htm
      have hb : (l "o" + l "t").toNat < (γ.arrs "ans").length := by omega
      wp_if h
      · wp_steps
        wp_eval [invAd]
        refine ⟨ho, hm, by omega, by omega, pos_hit _ _ _ _ ht0 ?_ hp⟩
        rw [← ho, show (l "o").toNat + (l "t").toNat = (l "o" + l "t").toNat by omega]
        exact h.2
      · wp_steps
        wp_eval [invAd]
        refine ⟨ho, hm, by omega, by omega, pos_miss _ _ _ _ ht0 ?_ hp⟩
        rw [← ho, show (l "o").toNat + (l "t").toNat = (l "o" + l "t").toNat by omega]
        exact h.2
      · omega
    case exit =>
      rintro ⟨γ', l⟩ ⟨hgl, ho, hm, ht0, htm, hp⟩ hg
      obtain rfl : γ = γ' := hgl.symm
      wp_eval at hg ho hm ht0 htm
      wp_steps
      try simp only [Contract.returning]
      wp_eval
      change Pos _ _ (l "t") (l "c") at hp
      rw [show l "t" = (γ.arrs "nim")[i.toNat]?.getD 0 by omega] at hp
      exact hp

/-- The main loop: the globals are the entry ones but for `w`, and names `0..q` are done. -/
def invL (γ : GlobalState) (τ : State) : Prop :=
  ∃ W : List Int, τ.glob = ⟨γ.vars, upd γ.arrs "w" W⟩ ∧ W.length = (γ.vars "S").toNat ∧
    0 ≤ τ.lv "q" ∧ τ.lv "q" ≤ γ.vars "S" ∧
    ∀ q : Nat, q < (τ.lv "q").toNat → DoneV γ ((γ.arrs "sym")[q]?.getD 0) (W[q]?.getD 0)

/-- After `WHEN i >= 0`: `n` is what the rule asks for the name `s`. -/
def MidL (γ G : GlobalState) (q s : Int) (τ : State) : Prop :=
  τ.glob = G ∧ τ.lv "q" = q ∧ DoneV γ s (τ.lv "n")

/-- After `WHEN isAsync[i] == 1`: `n` counts the async warning. -/
def MidA (γ G : GlobalState) (q s i : Int) (τ : State) : Prop :=
  τ.glob = G ∧ τ.lv "q" = q ∧ τ.lv "s" = s ∧ τ.lv "i" = i ∧ 0 ≤ τ.lv "n" ∧
    (0 < τ.lv "n" ↔ (γ.arrs "isAsync")[i.toNat]?.getD 0 = 1)

set_option maxHeartbeats 1000000 in
theorem body_lintFunctions :
    ProcWp (specContracts prog.table specs) lfSpec prog.table "lintFunctions" := by
  refine ⟨lintFunctions, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [], _ =>
    obtain ⟨hRok, hFok, hS0, hsym, hw⟩ := hpre
    dsimp only at hRok hFok hS0 hsym hw
    have hF := hFok
    unfold FunsOk at hF
    obtain ⟨hF0, hfid, hisA, hnnd, hioff, hnim, hNA0, hans, hff⟩ := hF
    simp only [lintFunctions, lfSpec]
    wp_steps
    wp_while invL γ
    case init =>
      simp only [invL]; wp_eval
      refine ⟨γ.arrs "w", glob_w γ, hw, ?_⟩
      first
        | exact ⟨hS0, fun q hq => by simp at hq⟩
        | exact ⟨by omega, hS0, fun q hq => by simp at hq⟩
        | exact hS0
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨W, hgW, hWl, hq0, hqS, hdone⟩ hg
      simp only at hgW
      subst hgW
      wp_eval at hg hq0 hqS hdone
      have hbs : (l "q").toNat < (γ.arrs "sym").length := by omega
      wp_steps [hbs]
      wp_call
      case pre => wp_eval; exact ⟨hF0, hfid⟩
      case post =>
        intro iv g2 ⟨hg2, hlook⟩
        subst hg2
        wp_eval at hlook
        wp_step
        refine WpD.seq (MidL γ ⟨γ.vars, upd γ.arrs "w" W⟩ (l "q")
          ((γ.arrs "sym")[(l "q").toNat]?.getD 0)) ?_ ?_
        · wp_if hi
          · have ⟨hi0, hiF, hfi⟩ : 0 ≤ iv ∧ iv < γ.vars "F" ∧
                (γ.arrs "fid")[iv.toNat]?.getD 0 = (γ.arrs "sym")[(l "q").toNat]?.getD 0 := by
              unfold Look at hlook
              rcases hlook with ⟨h1, _⟩ | h
              · omega
              · exact h
            have hbA : iv.toNat < (γ.arrs "isAsync").length := by omega
            obtain ⟨hd0, _, _, _⟩ := hff iv.toNat (by omega)
            refine WpD.seq (MidA γ ⟨γ.vars, upd γ.arrs "w" W⟩ (l "q")
              ((γ.arrs "sym")[(l "q").toNat]?.getD 0) iv) ?_ ?_
            · wp_if ha1
              · wp_steps
                wp_eval [MidA]
                try simp only [true_iff]
                all_goals omega
              · wp_steps
                wp_eval [MidA]
                try simp only [false_iff]
                all_goals omega
              · omega
            · rintro ⟨g4, l4⟩ ⟨hg4, hq4, hs4, hi4, hn0, hniff⟩
              simp only at hg4
              subst hg4
              wp_eval at hq4 hs4 hi4 hn0 hniff
              have hbN : (l4 "i").toNat < (γ.arrs "nnd").length := by omega
              wp_steps [hbN]
              wp_call
              case pre => wp_eval; exact ⟨funsOk_w _ _ hFok, by omega, by omega⟩
              case post =>
                intro kv g5 ⟨hg5, hk⟩
                subst hg5
                wp_eval at hk
                rw [hi4] at hk
                wp_steps
                wp_call
                case pre => wp_eval; exact rulesOk_w _ _ hRok
                case post =>
                  intro cv g6 ⟨hg6, hc⟩
                  subst hg6
                  wp_eval at hc
                  rw [hs4] at hc
                  wp_if h3
                  · wp_steps
                    wp_eval [MidL, hq4, hi4]
                    exact done_of γ iv.toNat _ _ (l4 "n") kv cv 1 (by omega) hfi hn0 hniff hd0 hk hc
                      (by omega) (by omega) (by omega)
                  · wp_steps
                    wp_eval [MidL, hq4, hi4]
                    exact done_of γ iv.toNat _ _ (l4 "n") kv cv 0 (by omega) hfi hn0 hniff hd0 hk hc
                      (by omega) (by omega) (by omega)
          · wp_steps
            wp_eval [MidL]
            unfold Look at hlook
            rcases hlook with ⟨_, hn⟩ | ⟨h0, _, _⟩
            · exact Or.inl ⟨rfl, hn⟩
            · omega
        · rintro ⟨g3, l3⟩ ⟨hg3, hq3, hd3⟩
          simp only at hg3
          subst hg3
          wp_eval at hq3 hd3
          have hbw : (l3 "q").toNat < W.length := by omega
          have hq3' : 0 ≤ l3 "q" := by omega
          wp_steps [hbw, hq3']
          wp_eval [invL]
          refine ⟨W.set (l3 "q").toNat (l3 "n"), ?_, by rw [List.length_set]; exact hWl,
            by omega, by omega, ?_⟩
          · simp
          · intro q' hq'
            by_cases e : q' = (l3 "q").toNat
            · subst e
              rw [Lib.getD_set_self hbw, hq3]
              exact hd3
            · rw [Lib.getD_set_ne (Ne.symm e)]
              exact hdone q' (by omega)
    case exit =>
      rintro ⟨g, l⟩ ⟨W, hgW, hWl, hq0, hqS, hdone⟩ hg
      simp only at hgW
      subst hgW
      wp_eval at hg hq0 hqS hdone
      wp_steps
      try simp only [Contract.returning]
      wp_eval
      intro q hq
      exact hdone q (by omega)

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_lintFunctions
  · split at hs
    · cases hs; subst_vars; exact body_lookup
    · split at hs
      · cases hs; subst_vars; exact body_adapters
      · split at hs
        · cases hs; subst_vars; exact body_ruleCount
        · split at hs
          · cases hs; subst_vars; exact body_includes
          · cases hs

/-! ## The theorem -/

theorem lintFunctions_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hsym := hlen "sym"
  have hrs := hlen "rs"
  have haoff := hlen "aoff"
  have hnap := hlen "nap"
  have haps := hlen "aps"
  have hfid := hlen "fid"
  have hisA := hlen "isAsync"
  have hnnd := hlen "nnd"
  have hioff := hlen "ioff"
  have hnim := hlen "nim"
  have hans := hlen "ans"
  have hw := hlen "w"
  simp [prog, findSize, evalExpr] at hsym hrs haoff hnap haps hfid hisA hnnd hioff hnim hans hw
  simp only [spec] at hpre
  obtain ⟨hS0, hR0, hA0, hF0, hNA0, hrr, hff, _, hfidd, hsymd, _, hlrs, hlaps⟩ := hpre
  try simp only [main]
  wp_call
  case pre =>
    try wp_eval
    refine ⟨?_, ?_, hS0, hsym, hw⟩
    · unfold RulesOk; exact ⟨hR0, hrs, haoff, hnap, hA0, haps, hrr⟩
    · unfold FunsOk
      exact ⟨hF0, hfid, hisA, hnnd, hioff, hnim, hNA0, hans, fun i hi => (hff i hi).2⟩
  case post =>
    intro v γ₁ hpost
    try wp_steps
    try simp only [spec]
    exact ⟨fun r hr => checked_all _ _ hfidd hsymd hpost _ (hlrs r hr),
      fun r hr t ht => checked_all _ _ hfidd hsymd hpost _ (hlaps r hr t ht)⟩

end Leadline.LintFunctions
