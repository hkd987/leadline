/-
The native-run check's encoding side for `encodeConfig` and `decodeConfig`: `prog`
and `spec` repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval` is
allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.ConfigRoundTrip

open LHL LHL.Interp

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

instance (s : List Int) (lo hi : Int) : Decidable (validList s lo hi) := by
  unfold validList; exact inferInstance
instance (σ : State) : Decidable (spec.pre σ) := by
  dsimp only [spec]; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  dsimp only [spec]; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-- The strings of the list `s[lo..hi)`, comma-separated. -/
def slice (st : State) (lo hi : GVar) : String :=
  ",".intercalate ((((st.arr "s").drop (st.gv lo).toNat).take (st.gv hi - st.gv lo).toNat).map
    toString)

/-- The decoded config as the driver prints it: each list as its strings, `_` for an
    absent language. -/
def decoded (st : State) : String :=
  let v (g : GVar) : String := toString (st.gv g)
  let lang (f lo hi : GVar) : String := if st.gv f = 1 then slice st lo hi else "_"
  " ".intercalate ["ok", v "d.schemaVersion", slice st "d.features.lo" "d.features.hi",
    lang "d.ts" "d.ts.lo" "d.ts.hi", lang "d.java" "d.java.lo" "d.java.hi",
    lang "d.py" "d.py.lo" "d.py.hi", v "d.commit", v "d.mode", v "d.min", v "d.scope",
    v "d.budget"]

/-- One case: the 17 values of `configNames`, then the strings of `s`. -/
def runCase (xs : List Int) : String :=
  let s := xs.drop 17
  let gvals : List (GVar × Int) := ("ns", (s.length : Int)) :: configNames.zip (xs.take 17)
  let contents : List (GAVar × Array Int) := [("s", s.toArray)]
  let σ := (entryState prog gvals contents).toState
  match prog.exec 5000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      let out := if e.state.gv "d.ok" = 1 then decoded e.state else "err"
      s!"{fmt xs} => {out} | spec: {sp}"
  | .done (.error _, _) => s!"{fmt xs} => FAULT | spec: no final state"
  | _ => s!"{fmt xs} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      IO.println (runCase ((l.splitOn " ").filterMap String.toInt?))

#eval runAll

end Leadline.ConfigRoundTrip
