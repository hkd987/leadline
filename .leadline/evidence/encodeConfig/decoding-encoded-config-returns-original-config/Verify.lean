/-
Leadline dogfood run: `encodeConfig` and `decodeConfig` in `packages/core/src/config.ts`
(copied unchanged as `config.ts`, with the `reader` it uses from `json.ts`), against the
rule "Decoding an encoded config returns the original config" (pattern: round-trip).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.ConfigRoundTrip

open LHL LHL.WP LHL.Interp

/-! ## Encoding

Values are integers:

* A string is a distinct integer per distinct string (strings are only
  copied, compared with the allowed values, and tested for being empty):
  `""` is 0; the `MODES` are 1 (`advisory`) and 2 (`enforced`), the `SCOPES`
  3 (`tagged`) and 4 (`exported`); every other non-empty string is at least 5.
* A number (`schemaVersion`, `minRulesPerFunction`, `budgetMinutesPerRule`)
  is the integer itself.
* A list of strings (`features`, and each language's globs) is a slice
  `s[lo..hi)` of the global array `s` of string codes.  The pair `(lo, hi)`
  is the reference to the list: the encoder and the decoder pass lists on
  without copying them.
* `domain` has one presence flag per language of `LANGUAGES` (`typescript`,
  `java`, `python`): 1 when the key is present, with its globs' slice, and 0
  when it is absent (`exactOptionalPropertyTypes` rules out a present key
  holding `undefined`).

`Config` is the globals `c.*`.  The JSON object `encodeConfig` returns is the
globals `o.*`: the encoder writes every key of the object whatever the config,
each holding a number, a string, a list of strings or an object as the
decoder expects, so `isObject`, the `in` tests, `onlyKeys`, `Array.isArray`
and `typeof` always pass on it and are not encoded.
`if (globs !== undefined) domain[language] = globs` is the copy of the flag
and the slice: an absent language stays absent.

The reader calls are procedures: `str`, `oneOf` and `integer` return the
value read, or -2 for `undefined` with one error recorded; `strArr`
(`stringArray`) returns 1 when the slice is a valid list, the decoded list
being that same slice, and -2 otherwise.  `ne` counts the errors of the
top-level reader (with `codeProof`'s, which it takes over), `de` those of
`decodeDomain` and `pe` those of `decodePolicy`.  The locals `ts`, `java` and
`py` are the keys of `decodeDomain`'s result (0 absent, 1 present).  The
decoded config is the globals `d.*`, `d.ok` 1 for `ok(…)` and 0 for
`err(…)`.  The harness `main` is `encodeConfig`'s body, then
`decodeConfig`'s on its result. -/

/-- `r.string(key)`: a present value must be a non-empty string. -/
def str : Proc where
  params := ["x"]
  locals := []
  body := IF (V "x" >=? 1) (RETURN (V "x")) (RETURN (-2))

/-- `r.oneOf(key, allowed)`, the allowed strings being `lo..hi`. -/
def oneOf : Proc where
  params := ["x", "lo", "hi"]
  locals := []
  body := IF (V "lo" <=? V "x" &&? V "x" <=? V "hi") (RETURN (V "x")) (RETURN (-2))

/-- `r.integer(key, min)`. -/
def integer : Proc where
  params := ["x", "min"]
  locals := []
  body := IF (V "x" >=? V "min") (RETURN (V "x")) (RETURN (-2))

/-- `r.stringArray(key)` on the slice `s[lo..hi)`: a non-empty list whose
    every string is non-empty (`every` without the early exit: the test has
    no side effect). -/
def strArr : Proc where
  params := ["lo", "hi"]
  locals := ["i", "bad"]
  body :=
    IF (V "hi" <=? V "lo") (RETURN (-2)) (
      "i" ::= V "lo" ;;
      WHILE (V "i" <? V "hi")
        (WHEN (A "s" (V "i") <? 1) ("bad" ::= 1) ;;
          "i" ::= V "i" + 1) ;;
      IF (V "bad" ==? 1) (RETURN (-2)) (RETURN 1))

/-- `encodeConfig(config)`, writing the object `o`. -/
def encodeConfig : Cmd :=
  G "o.schemaVersion" ::= G "c.schemaVersion" ;;
  G "o.features.lo" ::= G "c.features.lo" ;;
  G "o.features.hi" ::= G "c.features.hi" ;;
  G "o.ts" ::= G "c.ts" ;;
  G "o.ts.lo" ::= G "c.ts.lo" ;;
  G "o.ts.hi" ::= G "c.ts.hi" ;;
  G "o.java" ::= G "c.java" ;;
  G "o.java.lo" ::= G "c.java.lo" ;;
  G "o.java.hi" ::= G "c.java.hi" ;;
  G "o.py" ::= G "c.py" ;;
  G "o.py.lo" ::= G "c.py.lo" ;;
  G "o.py.hi" ::= G "c.py.hi" ;;
  G "o.commit" ::= G "c.commit" ;;
  G "o.mode" ::= G "c.mode" ;;
  G "o.min" ::= G "c.min" ;;
  G "o.scope" ::= G "c.scope" ;;
  G "o.budget" ::= G "c.budget"

/-- `decodeConfig(o)`, with `decodeDomain` and `decodePolicy` inlined. -/
def decodeConfig : Cmd :=
  WHEN (G "o.schemaVersion" !=? 1) ("ne" ::= V "ne" + 1) ;;
  "features" ::= CALL "strArr" [G "o.features.lo", G "o.features.hi"] ;;
  WHEN (V "features" ==? -2) ("ne" ::= V "ne" + 1) ;;
  -- decodeDomain
  WHEN (G "o.ts" ==? 1) (
    "globs" ::= CALL "strArr" [G "o.ts.lo", G "o.ts.hi"] ;;
    IF (V "globs" ==? -2) ("de" ::= V "de" + 1) ("ts" ::= 1)) ;;
  WHEN (G "o.java" ==? 1) (
    "globs" ::= CALL "strArr" [G "o.java.lo", G "o.java.hi"] ;;
    IF (V "globs" ==? -2) ("de" ::= V "de" + 1) ("java" ::= 1)) ;;
  WHEN (G "o.py" ==? 1) (
    "globs" ::= CALL "strArr" [G "o.py.lo", G "o.py.hi"] ;;
    IF (V "globs" ==? -2) ("de" ::= V "de" + 1) ("py" ::= 1)) ;;
  WHEN (V "de" ==? 0 &&? V "ts" + V "java" + V "py" ==? 0) ("de" ::= V "de" + 1) ;;
  -- codeProof
  "commit" ::= CALL "str" [G "o.commit"] ;;
  WHEN (V "commit" ==? -2) ("ne" ::= V "ne" + 1) ;;
  -- decodePolicy: `?? DEFAULT_POLICY.…` stands in for an undefined value
  "mode" ::= CALL "oneOf" [G "o.mode", 1, 2] ;;
  WHEN (V "mode" ==? -2) ("pe" ::= V "pe" + 1 ;; "mode" ::= 1) ;;
  "min" ::= CALL "integer" [G "o.min", 1] ;;
  WHEN (V "min" ==? -2) ("pe" ::= V "pe" + 1 ;; "min" ::= 1) ;;
  "scope" ::= CALL "oneOf" [G "o.scope", 3, 4] ;;
  WHEN (V "scope" ==? -2) ("pe" ::= V "pe" + 1 ;; "scope" ::= 3) ;;
  "budget" ::= CALL "integer" [G "o.budget", 1] ;;
  WHEN (V "budget" ==? -2) ("ne" ::= V "ne" + 1) ;;
  IF (V "ne" + V "de" + V "pe" >? 0 ||? V "features" <? 0 ||? V "commit" <? 0 ||?
      V "budget" <? 0)
    (G "d.ok" ::= 0)
    (G "d.ok" ::= 1 ;;
      G "d.schemaVersion" ::= 1 ;;
      G "d.features.lo" ::= G "o.features.lo" ;;
      G "d.features.hi" ::= G "o.features.hi" ;;
      G "d.ts" ::= V "ts" ;;
      G "d.ts.lo" ::= G "o.ts.lo" ;;
      G "d.ts.hi" ::= G "o.ts.hi" ;;
      G "d.java" ::= V "java" ;;
      G "d.java.lo" ::= G "o.java.lo" ;;
      G "d.java.hi" ::= G "o.java.hi" ;;
      G "d.py" ::= V "py" ;;
      G "d.py.lo" ::= G "o.py.lo" ;;
      G "d.py.hi" ::= G "o.py.hi" ;;
      G "d.commit" ::= V "commit" ;;
      G "d.mode" ::= V "mode" ;;
      G "d.min" ::= V "min" ;;
      G "d.scope" ::= V "scope" ;;
      G "d.budget" ::= V "budget")

def main : Proc where
  params := []
  locals := ["ne", "de", "pe", "features", "globs", "ts", "java", "py", "commit", "mode",
    "min", "scope", "budget"]
  body := encodeConfig ;; decodeConfig

def configNames : List GVar := ["c.schemaVersion", "c.features.lo", "c.features.hi",
  "c.ts", "c.ts.lo", "c.ts.hi", "c.java", "c.java.lo", "c.java.hi", "c.py", "c.py.lo",
  "c.py.hi", "c.commit", "c.mode", "c.min", "c.scope", "c.budget"]

def objectNames : List GVar := ["o.schemaVersion", "o.features.lo", "o.features.hi",
  "o.ts", "o.ts.lo", "o.ts.hi", "o.java", "o.java.lo", "o.java.hi", "o.py", "o.py.lo",
  "o.py.hi", "o.commit", "o.mode", "o.min", "o.scope", "o.budget"]

def decodedNames : List GVar := ["d.schemaVersion", "d.features.lo", "d.features.hi",
  "d.ts", "d.ts.lo", "d.ts.hi", "d.java", "d.java.lo", "d.java.hi", "d.py", "d.py.lo",
  "d.py.hi", "d.commit", "d.mode", "d.min", "d.scope", "d.budget"]

def prog : Program where
  ints := ("ns" : GVar) :: configNames ++ objectNames ++ (("d.ok" : GVar) :: decodedNames)
  arrays := [("s", G "ns")]
  procs := [("main", main), ("str", str), ("oneOf", oneOf), ("integer", integer),
    ("strArr", strArr)]
  main := "main"

example : checkProgram prog = true := by decide +kernel

/-! ## Specification

Rule: "Decoding an encoded config returns the original config".
`Assumes: the config is well formed: schemaVersion 1, a non-empty code-proof
commit, a known mode and scope, and non-empty lists of non-empty strings for
the features and for each language it names, with at least one language`;
`Assumes: minRulesPerFunction and budgetMinutesPerRule are integers of at
least 1`.

`pre`: `schemaVersion` is 1; `features` is a valid list (a slice of `s` in
bounds, non-empty, every string non-empty); each language is absent, or
present with a valid list, and at least one is present; the commit is
non-empty; the mode and the scope are allowed values; `minRulesPerFunction`
and `budgetMinutesPerRule` are at least 1.  `post`: decoding succeeds, and
the decoded config has every field of the original with the same value: the
same lists (same slices, and `s` unchanged), the same languages present, each
with the same globs. -/

/-- `s[lo..hi)` is a valid list: in bounds, non-empty, every string non-empty. -/
def validList (s : List Int) (lo hi : Int) : Prop :=
  0 ≤ lo ∧ lo < hi ∧ hi ≤ s.length ∧
    ∀ k : Nat, k < s.length → lo ≤ k → k < hi → 1 ≤ s.getD k 0

def spec : Spec where
  pre := fun σ =>
    σ.gv "c.schemaVersion" = 1 ∧
    validList (σ.arr "s") (σ.gv "c.features.lo") (σ.gv "c.features.hi") ∧
    (σ.gv "c.ts" = 0 ∨
      (σ.gv "c.ts" = 1 ∧ validList (σ.arr "s") (σ.gv "c.ts.lo") (σ.gv "c.ts.hi"))) ∧
    (σ.gv "c.java" = 0 ∨
      (σ.gv "c.java" = 1 ∧ validList (σ.arr "s") (σ.gv "c.java.lo") (σ.gv "c.java.hi"))) ∧
    (σ.gv "c.py" = 0 ∨
      (σ.gv "c.py" = 1 ∧ validList (σ.arr "s") (σ.gv "c.py.lo") (σ.gv "c.py.hi"))) ∧
    (σ.gv "c.ts" = 1 ∨ σ.gv "c.java" = 1 ∨ σ.gv "c.py" = 1) ∧
    1 ≤ σ.gv "c.commit" ∧
    1 ≤ σ.gv "c.mode" ∧ σ.gv "c.mode" ≤ 2 ∧
    1 ≤ σ.gv "c.min" ∧
    3 ≤ σ.gv "c.scope" ∧ σ.gv "c.scope" ≤ 4 ∧
    1 ≤ σ.gv "c.budget"
  post := fun σ e =>
    e.state.gv "d.ok" = 1 ∧
    e.state.gv "d.schemaVersion" = σ.gv "c.schemaVersion" ∧
    e.state.gv "d.features.lo" = σ.gv "c.features.lo" ∧
    e.state.gv "d.features.hi" = σ.gv "c.features.hi" ∧
    e.state.gv "d.ts" = σ.gv "c.ts" ∧
    (σ.gv "c.ts" = 1 →
      e.state.gv "d.ts.lo" = σ.gv "c.ts.lo" ∧ e.state.gv "d.ts.hi" = σ.gv "c.ts.hi") ∧
    e.state.gv "d.java" = σ.gv "c.java" ∧
    (σ.gv "c.java" = 1 →
      e.state.gv "d.java.lo" = σ.gv "c.java.lo" ∧ e.state.gv "d.java.hi" = σ.gv "c.java.hi") ∧
    e.state.gv "d.py" = σ.gv "c.py" ∧
    (σ.gv "c.py" = 1 →
      e.state.gv "d.py.lo" = σ.gv "c.py.lo" ∧ e.state.gv "d.py.hi" = σ.gv "c.py.hi") ∧
    e.state.gv "d.commit" = σ.gv "c.commit" ∧
    e.state.gv "d.mode" = σ.gv "c.mode" ∧
    e.state.gv "d.min" = σ.gv "c.min" ∧
    e.state.gv "d.scope" = σ.gv "c.scope" ∧
    e.state.gv "d.budget" = σ.gv "c.budget" ∧
    e.state.arr "s" = σ.arr "s"

/-! ## Checks against the tests

The rule's scenario: the default config for "typescript, python" pinned to
"cfc4616" decodes to itself.  Also: all three languages with the other mode
and scope and other numbers; and an empty features list, an empty glob, no
language, an empty commit, a scope given as the mode, a mode given as the
scope, `minRulesPerFunction` 0, `budgetMinutesPerRule` 0 and
`schemaVersion` 2 are errors.  `post` accepts a faithful decoding and
rejects one that drops a language. -/

/-- The strings: `features/**/*.feature` (5), the three default globs (6, 7,
    8), `cfc4616` (9), two more globs (10, 11). -/
def strings : List Int := [5, 6, 7, 8, 9, 10, 11]

def input (vs : List Int) (s : List Int) : State :=
  mkEntry prog (vals (("ns", (s.length : Int)) :: configNames.zip vs)) (arrs [("s", s)])

/-- `d.ok`, then the decoded fields, after running `main`; `none` on a fault. -/
def result (vs : List Int) (s : List Int := strings) : Option (List Int) :=
  match runMain prog 5000 (input vs s) [] with
  | .done (.ok e, _) => some (e.state.gv "d.ok" :: decodedNames.map e.state.gv)
  | _ => none

/-- `defaultConfig(['typescript', 'python'], 'cfc4616')`. -/
def twoLangs : List Int := [1, 0, 1, 1, 1, 2, 0, 0, 0, 1, 3, 4, 9, 1, 1, 3, 20]

/-- Every language, two globs for java, `enforced`, `exported`. -/
def full : List Int := [1, 0, 1, 1, 1, 2, 1, 5, 7, 1, 3, 4, 9, 2, 3, 4, 45]

def okOf (vs : List Int) (s : List Int := strings) : Option Int :=
  (result vs s).map (·.headD 9)

example : result twoLangs = some (1 :: twoLangs) := by decide
example : result full = some (1 :: full) := by decide
example : okOf (full.set 2 0) = some 0 := by decide
example : okOf full [5, 6, 7, 8, 9, 0, 11] = some 0 := by decide
example : okOf ((full.set 3 0).set 6 0 |>.set 9 0) = some 0 := by decide
example : okOf (full.set 12 0) = some 0 := by decide
example : okOf (full.set 13 3) = some 0 := by decide
example : okOf (full.set 15 2) = some 0 := by decide
example : okOf (full.set 14 0) = some 0 := by decide
example : okOf (full.set 16 0) = some 0 := by decide
example : okOf (full.set 0 2) = some 0 := by decide

def final (vs ds : List Int) : State :=
  (decodedNames.zip ds).foldl (fun σ (g, v) => σ.updGVar g v)
    ((input vs strings).updGVar "d.ok" 1)

example : spec.post (input twoLangs strings) (.ok (final twoLangs twoLangs)) := by
  simp only [spec]; decide
example : ¬ spec.post (input twoLangs strings) (.ok (final twoLangs (twoLangs.set 9 0))) := by
  simp only [spec]; decide

/-! ## Proof

Each reader's contract: globals unchanged, and on a valid value it returns the
value (`strArr`: 1).  `strArr`'s loop keeps "every string of `s[lo..i)` is
non-empty → `bad` is 0".  `main` is cut after `encodeConfig` (`Encoded`: the
object holds the config's fields), then after each language of
`decodeDomain` (`Mid`: no error so far, and the languages decoded so far);
the rest runs straight through, one field at a time (`field_step`). -/

def strSpec : Contract :=
  .returning (fun _ => True) fun i v γ' => γ' = i.1 ∧ (1 ≤ i.2.headD 0 → v = i.2.headD 0)

def oneOfSpec : Contract :=
  .returning (fun _ => True) fun i v γ' =>
    γ' = i.1 ∧ (i.2.getD 1 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ i.2.getD 2 0 → v = i.2.headD 0)

def integerSpec : Contract :=
  .returning (fun _ => True) fun i v γ' =>
    γ' = i.1 ∧ (i.2.getD 1 0 ≤ i.2.headD 0 → v = i.2.headD 0)

def strArrSpec : Contract :=
  .returning (fun i => 0 ≤ i.2.headD 0 ∧ i.2.getD 1 0 ≤ (i.1.arrs "s").length)
    fun i v γ' => γ' = i.1 ∧ (validList (i.1.arrs "s") (i.2.headD 0) (i.2.getD 1 0) → v = 1)

def specs : List (PName × Contract) :=
  [("str", strSpec), ("oneOf", oneOfSpec), ("integer", integerSpec), ("strArr", strArrSpec)]

theorem body_str : ProcWp (specContracts prog.table specs) strSpec prog.table "str" := by
  refine ⟨str, rfl, fun ⟨γ, vs⟩ hlen _ => ?_⟩
  match vs, hlen with
  | [x], _ =>
    simp only [str, strSpec]
    wp_if_core h
    all_goals (try wp_steps)
    all_goals (try simp only [Contract.returning])
    all_goals (try wp_eval)
    all_goals (try and_intros)
    all_goals first | rfl | trivial | omega | (intro hh; omega)

theorem body_oneOf : ProcWp (specContracts prog.table specs) oneOfSpec prog.table "oneOf" := by
  refine ⟨oneOf, rfl, fun ⟨γ, vs⟩ hlen _ => ?_⟩
  match vs, hlen with
  | [x, lo, hi], _ =>
    simp only [oneOf, oneOfSpec]
    wp_if_core h
    all_goals (try wp_steps)
    all_goals (try simp only [Contract.returning])
    all_goals (try wp_eval)
    all_goals (try and_intros)
    all_goals first | rfl | trivial | omega | (intro hh; omega)

theorem body_integer : ProcWp (specContracts prog.table specs) integerSpec prog.table "integer" := by
  refine ⟨integer, rfl, fun ⟨γ, vs⟩ hlen _ => ?_⟩
  match vs, hlen with
  | [x, m], _ =>
    simp only [integer, integerSpec]
    wp_if_core h
    all_goals (try wp_steps)
    all_goals (try simp only [Contract.returning])
    all_goals (try wp_eval)
    all_goals (try and_intros)
    all_goals first | rfl | trivial | omega | (intro hh; omega)

/-- `strArr`'s loop: globals unchanged, `lo ≤ i ≤ hi`, and `bad` is 0 while
    every string of `s[lo..i)` is non-empty. -/
def inv (γ : GlobalState) (lo hi : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "lo" = lo ∧ τ.lv "hi" = hi ∧ lo ≤ τ.lv "i" ∧ τ.lv "i" ≤ hi ∧
    ((∀ k : Nat, k < (γ.arrs "s").length → lo ≤ k → k < τ.lv "i" →
      1 ≤ (γ.arrs "s").getD k 0) → τ.lv "bad" = 0)

theorem body_strArr : ProcWp (specContracts prog.table specs) strArrSpec prog.table "strArr" := by
  refine ⟨strArr, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [lo, hi], _ =>
    obtain ⟨hlo, hhi⟩ := hpre
    simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero] at hlo hhi
    simp only [strArr, strArrSpec]
    wp_if h
    · wp_steps
      simp only [Contract.returning]
      wp_eval at h ⊢
      exact fun hv => absurd hv.2.1 (by omega)
    · wp_steps
      wp_while inv γ lo hi
      case init => simp only [inv]; wp_eval; omega
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨γ', l⟩ ⟨hgl, hlov, hhiv, hi0, hin, hbad⟩ hg
        obtain rfl : γ = γ' := hgl.symm
        wp_eval at hg hlov hhiv hi0 hin hbad
        wp_if h2
        · wp_steps
          wp_eval [inv, hlov, hhiv]
          refine ⟨by omega, by omega, fun hall => ?_⟩
          have := hall (l "i").toNat h2.1.2 (by omega) (by omega)
          omega
        · wp_steps
          wp_eval [inv, hlov, hhiv]
          exact ⟨by omega, by omega, fun hall => hbad fun k hk h1 h3 => hall k hk h1 (by omega)⟩
        · constructor <;> omega
      case exit =>
        rintro ⟨γ', l⟩ ⟨hgl, hlov, hhiv, hi0, hin, hbad⟩ hg
        obtain rfl : γ' = γ := hgl
        wp_eval at hg hlov hhiv hi0 hin hbad
        wp_if h3
        · wp_steps
          simp only [Contract.returning]
          wp_eval
          intro hv
          have := hbad fun k hk h1 _ => hv.2.2.2 k hk h1 (by omega)
          omega
        · wp_steps
          simp only [Contract.returning]
          wp_eval

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_str
  · split at hs
    · cases hs; subst_vars; exact body_oneOf
    · split at hs
      · cases hs; subst_vars; exact body_integer
      · split at hs
        · cases hs; subst_vars; exact body_strArr
        · cases hs

theorem hs_str : specOf specs "str" = some strSpec := rfl
theorem hs_oneOf : specOf specs "oneOf" = some oneOfSpec := rfl
theorem hs_integer : specOf specs "integer" = some integerSpec := rfl
theorem hs_strArr : specOf specs "strArr" = some strArrSpec := rfl
theorem hp_str : prog.table "str" = some str := rfl
theorem hp_oneOf : prog.table "oneOf" = some oneOf := rfl
theorem hp_integer : prog.table "integer" = some integer := rfl
theorem hp_strArr : prog.table "strArr" = some strArr := rfl

/-- A reader call whose contract gives back the value `v₀` and leaves the globals alone. -/
theorem call_step {x : Var} {p : PName} {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {args : List Expr} {proc : Proc}
    {c : Cmd} {Q : Exit → Prop} {σ : State} (v₀ : Int) (vs : List Int)
    (hs : specOf specs p = some (.returning pre post)) (hp : prog.table p = some proc)
    (ha : evalArgs args σ = .ok vs) (hlen : vs.length = proc.params.length)
    (hpre : pre (σ.glob, vs))
    (hpost : ∀ v γ', post (σ.glob, vs) v γ' → γ' = σ.glob ∧ v = v₀)
    (h : WpD prog.table (specContracts prog.table specs) c Q (σ.updLocal x v₀)) :
    WpD prog.table (specContracts prog.table specs) (.seq (.lcall x p args) c) Q σ := by
  refine WpD.seq (fun τ => τ = σ.updLocal x v₀) ?_ ?_
  · refine WpD.lcall_returning hs ha hp hlen hpre fun v γ' hvγ => ?_
    obtain ⟨rfl, rfl⟩ := hpost v γ' hvγ
    first | exact rfl | (simp only [onOk_ok]; rfl)
  · rintro τ rfl
    exact h

/-- An error check whose guard is false. -/
theorem when_false {b : BExpr} {c₁ c : Cmd} {Q : Exit → Prop} {σ : State}
    (hb : evalBExpr b σ = .ok false)
    (h : WpD prog.table (specContracts prog.table specs) c Q σ) :
    WpD prog.table (specContracts prog.table specs) (WHEN b c₁ ;; c) Q σ :=
  WpD.ite_false_seq hb (WpD.skip_seq h)

/-- A reader's result other than -2 is no error. -/
theorem guard_ne {x : Var} {σ : State} {v₀ : Int} (hne : v₀ ≠ -2) :
    evalBExpr (V x ==? -2) (σ.updLocal x v₀) = .ok false := by
  first
    | (wp_eval [hne]; done)
    | (wp_eval; simp [hne])
    | (wp_eval; omega)

/-- One field of `decodeConfig`: read it, then its error check. -/
theorem field_step {x : Var} {p : PName} {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {args : List Expr} {proc : Proc}
    {b c : Cmd} {Q : Exit → Prop} {σ : State} (v₀ : Int) (vs : List Int)
    (hs : specOf specs p = some (.returning pre post)) (hp : prog.table p = some proc)
    (ha : evalArgs args σ = .ok vs) (hlen : vs.length = proc.params.length)
    (hpre : pre (σ.glob, vs))
    (hpost : ∀ v γ', post (σ.glob, vs) v γ' → γ' = σ.glob ∧ v = v₀) (hne : v₀ ≠ -2)
    (h : WpD prog.table (specContracts prog.table specs) c Q (σ.updLocal x v₀)) :
    WpD prog.table (specContracts prog.table specs)
      (x ::= CALL p args ;; WHEN (V x ==? -2) b ;; c) Q σ :=
  call_step v₀ vs hs hp ha hlen hpre hpost (when_false (guard_ne hne) h)

/-- After `encodeConfig`: the object holds the config's fields, the arrays and
    the locals are untouched. -/
def Encoded (g : GVar → Int) (contents : GAVar → List Int) (τ : State) : Prop :=
  τ.loc = (fun _ => 0) ∧ τ.glob.arrs = contents ∧
  τ.glob.vars "o.schemaVersion" = g "c.schemaVersion" ∧
  τ.glob.vars "o.features.lo" = g "c.features.lo" ∧
  τ.glob.vars "o.features.hi" = g "c.features.hi" ∧
  τ.glob.vars "o.ts" = g "c.ts" ∧
  τ.glob.vars "o.ts.lo" = g "c.ts.lo" ∧
  τ.glob.vars "o.ts.hi" = g "c.ts.hi" ∧
  τ.glob.vars "o.java" = g "c.java" ∧
  τ.glob.vars "o.java.lo" = g "c.java.lo" ∧
  τ.glob.vars "o.java.hi" = g "c.java.hi" ∧
  τ.glob.vars "o.py" = g "c.py" ∧
  τ.glob.vars "o.py.lo" = g "c.py.lo" ∧
  τ.glob.vars "o.py.hi" = g "c.py.hi" ∧
  τ.glob.vars "o.commit" = g "c.commit" ∧
  τ.glob.vars "o.mode" = g "c.mode" ∧
  τ.glob.vars "o.min" = g "c.min" ∧
  τ.glob.vars "o.scope" = g "c.scope" ∧
  τ.glob.vars "o.budget" = g "c.budget"

theorem encode_step (gv : GVar → Int) (contents : GAVar → List Int) (Q : Exit → Prop) :
    WpD prog.table (specContracts prog.table specs) encodeConfig (onOk (Encoded gv contents) Q)
      { glob := { vars := gv, arrs := contents }, loc := fun _ => 0 } := by
  unfold encodeConfig
  wp_steps
  simp only [onOk_ok, Encoded]
  wp_eval
  all_goals (try and_intros)
  all_goals first | rfl | trivial

/-- A language's key in the object: absent (0), or present (1) with a valid list. -/
def Slot (γ : GlobalState) (f lo hi : GVar) : Prop :=
  γ.vars f = 0 ∨ (γ.vars f = 1 ∧ validList (γ.arrs "s") (γ.vars lo) (γ.vars hi))

/-- While `decodeDomain` runs: the globals as encoded, no error so far, `features`
    read, and the languages decoded so far. -/
def Mid (γ : GlobalState) (ts java py : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.loc "ne" = 0 ∧ τ.loc "de" = 0 ∧ τ.loc "pe" = 0 ∧ τ.loc "features" = 1 ∧
    τ.loc "ts" = ts ∧ τ.loc "java" = java ∧ τ.loc "py" = py

theorem ts_step (γ : GlobalState) (τ : State) (Q : Exit → Prop) (hτ : Mid γ 0 0 0 τ)
    (hf : Slot γ "o.ts" "o.ts.lo" "o.ts.hi") :
    WpD prog.table (specContracts prog.table specs)
      (WHEN (G "o.ts" ==? 1) (
        "globs" ::= CALL "strArr" [G "o.ts.lo", G "o.ts.hi"] ;;
        IF (V "globs" ==? -2) ("de" ::= V "de" + 1) ("ts" ::= 1)))
      (onOk (Mid γ (γ.vars "o.ts") 0 0) Q) τ := by
  obtain ⟨γ', l⟩ := τ
  obtain ⟨hg, hne, hde, hpe, hft, hts, hjava, hpy⟩ := hτ
  simp only at hg hne hde hpe hft hts hjava hpy; subst hg
  rcases hf with h0 | ⟨h1, hv⟩
  · refine WpD.ite_false (by wp_eval [h0]) ?_
    wp_steps
    simp only [onOk_ok, Mid]
    exact ⟨trivial, hne, hde, hpe, hft, by rw [hts, h0], hjava, hpy⟩
  · refine WpD.ite_true (by wp_eval [h1]) ?_
    refine call_step 1 [γ'.vars "o.ts.lo", γ'.vars "o.ts.hi"] hs_strArr hp_strArr (by wp_eval) rfl
      ⟨hv.1, hv.2.2.1⟩ (fun _ _ h => ⟨h.1, h.2 hv⟩) ?_
    refine WpD.ite_false (by wp_eval) ?_
    wp_steps
    simp only [onOk_ok, Mid]
    wp_eval [hne, hde, hpe, hft, hjava, hpy, h1]

theorem java_step (γ : GlobalState) (t : Int) (τ : State) (Q : Exit → Prop)
    (hτ : Mid γ t 0 0 τ) (hf : Slot γ "o.java" "o.java.lo" "o.java.hi") :
    WpD prog.table (specContracts prog.table specs)
      (WHEN (G "o.java" ==? 1) (
        "globs" ::= CALL "strArr" [G "o.java.lo", G "o.java.hi"] ;;
        IF (V "globs" ==? -2) ("de" ::= V "de" + 1) ("java" ::= 1)))
      (onOk (Mid γ t (γ.vars "o.java") 0) Q) τ := by
  obtain ⟨γ', l⟩ := τ
  obtain ⟨hg, hne, hde, hpe, hft, hts, hjava, hpy⟩ := hτ
  simp only at hg hne hde hpe hft hts hjava hpy; subst hg
  rcases hf with h0 | ⟨h1, hv⟩
  · refine WpD.ite_false (by wp_eval [h0]) ?_
    wp_steps
    simp only [onOk_ok, Mid]
    exact ⟨trivial, hne, hde, hpe, hft, hts, by rw [hjava, h0], hpy⟩
  · refine WpD.ite_true (by wp_eval [h1]) ?_
    refine call_step 1 [γ'.vars "o.java.lo", γ'.vars "o.java.hi"] hs_strArr hp_strArr (by wp_eval)
      rfl ⟨hv.1, hv.2.2.1⟩ (fun _ _ h => ⟨h.1, h.2 hv⟩) ?_
    refine WpD.ite_false (by wp_eval) ?_
    wp_steps
    simp only [onOk_ok, Mid]
    wp_eval [hne, hde, hpe, hft, hts, hpy, h1]

theorem py_step (γ : GlobalState) (t j : Int) (τ : State) (Q : Exit → Prop)
    (hτ : Mid γ t j 0 τ) (hf : Slot γ "o.py" "o.py.lo" "o.py.hi") :
    WpD prog.table (specContracts prog.table specs)
      (WHEN (G "o.py" ==? 1) (
        "globs" ::= CALL "strArr" [G "o.py.lo", G "o.py.hi"] ;;
        IF (V "globs" ==? -2) ("de" ::= V "de" + 1) ("py" ::= 1)))
      (onOk (Mid γ t j (γ.vars "o.py")) Q) τ := by
  obtain ⟨γ', l⟩ := τ
  obtain ⟨hg, hne, hde, hpe, hft, hts, hjava, hpy⟩ := hτ
  simp only at hg hne hde hpe hft hts hjava hpy; subst hg
  rcases hf with h0 | ⟨h1, hv⟩
  · refine WpD.ite_false (by wp_eval [h0]) ?_
    wp_steps
    simp only [onOk_ok, Mid]
    exact ⟨trivial, hne, hde, hpe, hft, hts, hjava, by rw [hpy, h0]⟩
  · refine WpD.ite_true (by wp_eval [h1]) ?_
    refine call_step 1 [γ'.vars "o.py.lo", γ'.vars "o.py.hi"] hs_strArr hp_strArr (by wp_eval)
      rfl ⟨hv.1, hv.2.2.1⟩ (fun _ _ h => ⟨h.1, h.2 hv⟩) ?_
    refine WpD.ite_false (by wp_eval) ?_
    wp_steps
    simp only [onOk_ok, Mid]
    wp_eval [hne, hde, hpe, hft, hts, hjava, h1]

/-! ## The theorem -/

set_option maxHeartbeats 4000000 in
theorem encodeConfig_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  simp only [spec] at hpre
  wp_eval at hpre
  obtain ⟨hsv, hfeat, hts, hjava, hpy, hone, hcommit, hm1, hm2, hmin, hs3, hs4, hbudget⟩ := hpre
  have hts0 : 0 ≤ gv "c.ts" := by rcases hts with h | ⟨h, -⟩ <;> omega
  have hjava0 : 0 ≤ gv "c.java" := by rcases hjava with h | ⟨h, -⟩ <;> omega
  have hpy0 : 0 ≤ gv "c.py" := by rcases hpy with h | ⟨h, -⟩ <;> omega
  refine WpD.seq (Encoded gv contents) (encode_step gv contents _) ?_
  rintro ⟨⟨vars, arrs⟩, l⟩ ⟨hl, harrs, hosv, hofl, hofh, hots, hotsl, hotsh, hoj, hojl, hojh, hopy, hopyl, hopyh, hoc, hom, homin, hosc, hob⟩
  simp only at hl harrs hosv hofl hofh hots hotsl hotsh hoj hojl hojh hopy hopyl hopyh hoc hom homin hosc hob
  subst l arrs
  unfold decodeConfig
  -- `schemaVersion` is 1
  refine when_false (by wp_eval [hosv, hsv]) ?_
  -- `features` reads back as written
  refine field_step 1 [gv "c.features.lo", gv "c.features.hi"] hs_strArr hp_strArr
    (by wp_eval [hofl, hofh]) rfl ⟨hfeat.1, hfeat.2.2.1⟩ (fun _ _ h => ⟨h.1, h.2 hfeat⟩) (by omega) ?_
  -- `decodeDomain`, one language at a time
  have hmid : Mid { vars := vars, arrs := contents } 0 0 0
      (({ glob := { vars := vars, arrs := contents }, loc := fun _ => 0 } : State).updLocal
        "features" 1) := by
    simp only [Mid]; wp_eval
  refine WpD.seq _ (ts_step _ _ _ hmid (by simp only [Slot, hots, hotsl, hotsh]; exact hts)) ?_
  intro τ₁ h₁
  refine WpD.seq _ (java_step _ _ _ _ h₁ (by simp only [Slot, hoj, hojl, hojh]; exact hjava)) ?_
  intro τ₂ h₂
  refine WpD.seq _ (py_step _ _ _ _ _ h₂ (by simp only [Slot, hopy, hopyl, hopyh]; exact hpy)) ?_
  rintro ⟨γ₃, l₃⟩ ⟨hg, hne, hde, hpe, hft, hts₃, hjava₃, hpy₃⟩
  simp only at hg hne hde hpe hft hts₃ hjava₃ hpy₃
  subst hg
  -- at least one language
  refine when_false (by wp_eval [hde, hts₃, hjava₃, hpy₃, hots, hoj, hopy]; omega) ?_
  -- the commit and the policy read back as written
  refine field_step (gv "c.commit") [gv "c.commit"] hs_str hp_str (by wp_eval [hoc]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 hcommit⟩) (by omega) ?_
  refine field_step (gv "c.mode") [gv "c.mode", 1, 2] hs_oneOf hp_oneOf (by wp_eval [hom]) rfl
    trivial (fun _ _ h => ⟨h.1, h.2 ⟨hm1, hm2⟩⟩) (by omega) ?_
  refine field_step (gv "c.min") [gv "c.min", 1] hs_integer hp_integer (by wp_eval [homin]) rfl
    trivial (fun _ _ h => ⟨h.1, h.2 hmin⟩) (by omega) ?_
  refine field_step (gv "c.scope") [gv "c.scope", 3, 4] hs_oneOf hp_oneOf (by wp_eval [hosc]) rfl
    trivial (fun _ _ h => ⟨h.1, h.2 ⟨hs3, hs4⟩⟩) (by omega) ?_
  refine field_step (gv "c.budget") [gv "c.budget", 1] hs_integer hp_integer (by wp_eval [hob])
    rfl trivial (fun _ _ h => ⟨h.1, h.2 hbudget⟩) (by omega) ?_
  -- no error: `ok(…)`
  refine WpD.ite_false ?_ ?_
  · wp_eval [hne, hde, hpe, hft]
    all_goals first | omega | (and_intros <;> omega)
  wp_steps
  simp only [spec]
  wp_eval [hosv, hofl, hofh, hots, hotsl, hotsh, hoj, hojl, hojh, hopy, hopyl, hopyh, hts₃,
    hjava₃, hpy₃, hsv]

end Leadline.ConfigRoundTrip
