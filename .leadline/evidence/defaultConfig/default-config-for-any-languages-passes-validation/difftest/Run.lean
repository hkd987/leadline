/-
The native-run check's encoding side for `defaultConfig`: `prog` and `spec` repeated from
`../Verify.lean`, run over `cases.txt` (the file named by `DIFFTEST_CASES`) with the compiled
interpreter. Not the checked file: `#eval` is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.DefaultConfig

open LHL LHL.Interp

/-! ## Encoding

Values are integers:

* A string is a distinct integer per distinct string (strings are only
  copied, compared with the allowed values, and tested for being empty):
  `""` is 0; the `MODES` are 1 (`advisory`) and 2 (`enforced`), the `SCOPES`
  3 (`tagged`) and 4 (`exported`); the literals of `defaultConfig` are 5
  (`features/**/*.feature`), 6 (`src/domain/**/*.ts`), 7
  (`src/main/java/**/domain/**/*.java`) and 8 (`src/**/domain/**/*.py`); every
  other non-empty string is at least 9.
* A language of `languages` is 1 (`typescript`), 2 (`java`) or 3 (`python`),
  in the order of `LANGUAGES`; any other string is another code.
* A number is the integer itself.
* A list of strings is a slice `s[lo..hi)` of the global array `s` of string
  codes, of length 4.  The pair `(lo, hi)` is the reference to the list: the
  functions pass lists on without copying them.  The four array literals of
  `defaultConfig` are the one-element slices `s[0..1)` (`features`), `s[1..2)`,
  `s[2..3)` and `s[3..4)` (the globs of `typescript`, `java` and `python`).
* `domain` has one presence flag per language of `LANGUAGES`: 1 when the key
  is present, with its globs' slice, and 0 when it is absent.

`languages` is the global array `langs` of length `nl`, the commit the
global `commit`.  `defaultConfig` is a procedure writing its result, the
`Config`, to the globals `c.*` (and its literals to `s`); `DEFAULT_POLICY`
and the other constants are inlined.  For a language outside `LANGUAGES`,
`domain[language] = globs[language]` adds a key holding `undefined`, which
`encodeConfig` never reads (it reads the keys of `LANGUAGES` only), so the
model adds nothing.

`encodeConfig` and `decodeConfig` are encoded as in the round-trip run
(`encodeConfig--decoding-encoded-config-returns-original-config`): the JSON
object is the globals `o.*`, written in full by the encoder, so `isObject`,
the `in` tests, `onlyKeys`, `Array.isArray` and `typeof` always pass on it
and are not encoded.  The reader calls are procedures: `str`, `oneOf` and
`integer` return the value read, or -2 for `undefined` with one error
recorded; `strArr` (`stringArray`) returns 1 when the slice is a valid list,
the decoded list being that same slice, and -2 otherwise.  `ne`, `de` and
`pe` count the errors of the top-level reader (with `codeProof`'s),
`decodeDomain` and `decodePolicy`; the locals `ts`, `java` and `py` are the
keys of `decodeDomain`'s result.  The decoded config is the globals `d.*`,
`d.ok` 1 for `ok(…)` and 0 for `err(…)`.  The harness `main` calls
`defaultConfig(languages, commit)`, then runs `encodeConfig`'s body on the
config and `decodeConfig`'s on the object, as the rule's scenario does. -/

/-- `defaultConfig(languages, codeProofCommit)`, with `languages` the array
    `langs[0..nl)` and `codeProofCommit` the parameter `commit`. -/
def defaultConfig : Proc where
  params := ["commit"]
  locals := ["i", "language"]
  body :=
    -- `globs`: the three glob lists
    "s"⟦1⟧ ::= 6 ;;
    "s"⟦2⟧ ::= 7 ;;
    "s"⟦3⟧ ::= 8 ;;
    -- `const domain = {}`
    G "c.ts" ::= 0 ;;
    G "c.java" ::= 0 ;;
    G "c.py" ::= 0 ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? G "nl") (
      "language" ::= A "langs" (V "i") ;;
      WHEN (V "language" ==? 1) (G "c.ts" ::= 1 ;; G "c.ts.lo" ::= 1 ;; G "c.ts.hi" ::= 2) ;;
      WHEN (V "language" ==? 2) (G "c.java" ::= 1 ;; G "c.java.lo" ::= 2 ;; G "c.java.hi" ::= 3) ;;
      WHEN (V "language" ==? 3) (G "c.py" ::= 1 ;; G "c.py.lo" ::= 3 ;; G "c.py.hi" ::= 4) ;;
      "i" ::= V "i" + 1) ;;
    -- the returned object
    G "c.schemaVersion" ::= 1 ;;
    "s"⟦0⟧ ::= 5 ;;
    G "c.features.lo" ::= 0 ;;
    G "c.features.hi" ::= 1 ;;
    G "c.commit" ::= V "commit" ;;
    G "c.mode" ::= 1 ;;
    G "c.min" ::= 1 ;;
    G "c.scope" ::= 3 ;;
    G "c.budget" ::= 20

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
  body := CALL "defaultConfig" [G "commit"] ;; encodeConfig ;; decodeConfig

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
  ints := ("nl" : GVar) :: ("commit" : GVar) :: configNames ++ objectNames ++
    (("d.ok" : GVar) :: decodedNames)
  arrays := [("langs", G "nl"), ("s", 4)]
  procs := [("main", main), ("defaultConfig", defaultConfig), ("str", str), ("oneOf", oneOf),
    ("integer", integer), ("strArr", strArr)]
  main := "main"

example : checkProgram prog = true := by decide +kernel

/-! ## Specification

Rule: "The default config for any languages passes validation".
`Assumes: at least one language is given, and each is typescript, java or
python`; `Assumes: the code-proof commit is a non-empty string`.

`pre`: `languages` has at least one element, each 1, 2 or 3; the commit is
non-empty (at least 1).  `post`: decoding the encoded default config
succeeds (`d.ok` is 1). -/

def spec : Spec where
  pre := fun σ =>
    1 ≤ σ.gv "nl" ∧
    (∀ k : Nat, k < (σ.arr "langs").length →
      1 ≤ (σ.arr "langs").getD k 0 ∧ (σ.arr "langs").getD k 0 ≤ 3) ∧
    1 ≤ σ.gv "commit"
  post := fun _ e => e.state.gv "d.ok" = 1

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

/-- One case: the commit, then the languages. -/
def runCase (xs : List Int) : String :=
  let langs := xs.drop 1
  let gvals : List (GVar × Int) := [("nl", (langs.length : Int)), ("commit", xs.headD 0)]
  let contents : List (GAVar × Array Int) := [("langs", langs.toArray), ("s", #[0, 0, 0, 0])]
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

end Leadline.DefaultConfig
