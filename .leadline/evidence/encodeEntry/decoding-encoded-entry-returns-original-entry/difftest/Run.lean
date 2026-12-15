/-
The native-run check's encoding side for `encodeEntry` and `decodeEntry`: `prog`
and `spec` repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.EntryRoundTrip

open LHL LHL.Interp

/-! ## Encoding

Values are integers:

* A string is a distinct integer per distinct string (strings are only
  copied, compared with the allowed values, and tested for being empty):
  `""` is 0; the allowed values are 1 to 14, in the order `LANGUAGES`
  (1 to 3), `PATTERNS` (4 to 9), `RESULTS` (10 to 12), `LANES` (13, 14);
  every other non-empty string is at least 15.
* A number is a distinct integer per distinct finite number, at least 0
  exactly when the number is at least 0 (`schemaVersion` is the number
  itself).
* `undefined`, and a key that is absent, is -1.  An optional object field
  (`counterexample`, `signOff`) is 1 when present, and its fields follow.

`Entry` is the globals `e.*`.  The JSON object `encodeEntry` returns is the
globals `o.*` (one per key of `ENTRY_KEYS`) and `cx.*`, `so.*` (the keys of
the nested `counterexample` and `signOff` objects): every key the encoder
writes is one of these, and each holds a string, a number or an object as
the decoder expects, so `isObject`, `typeof` and `onlyKeys` always pass on
it and are not encoded.  `if (x !== undefined) out[k] = x` is the copy
`o.k := e.k`: an absent field stays absent (-1).

`decodeEntry`'s reader calls are procedures returning the value read, or
-1 for `undefined` with no error, or -2 for `undefined` with one error
recorded; `ne` counts the errors, `cxErrors` and `soErrors` those of the
nested readers.  The decoded entry is the globals `d.*`, `d.ok` 1 for
`ok(…)` and 0 for `err(…)`; a decoded optional field is -1 when absent.
The harness `main` is `encodeEntry`'s body, then `decodeEntry`'s on its
result. -/

/-- `r.string(key)`, given the value at `key`: absent is "is required"; a present
    value must be a non-empty string. -/
def str : Proc where
  params := ["x"]
  locals := []
  body := IF (V "x" ==? -1) (RETURN (-2)) (IF (V "x" >=? 1) (RETURN (V "x")) (RETURN (-2)))

/-- `r.optionalString(key)`: absent is `undefined` without an error. -/
def optStr : Proc where
  params := ["x"]
  locals := []
  body := IF (V "x" ==? -1) (RETURN (-1)) (IF (V "x" >=? 1) (RETURN (V "x")) (RETURN (-2)))

/-- `r.oneOf(key, allowed)`, the allowed strings being `lo..hi`; absent is not among them. -/
def oneOf : Proc where
  params := ["x", "lo", "hi"]
  locals := []
  body := IF (V "lo" <=? V "x" &&? V "x" <=? V "hi") (RETURN (V "x")) (RETURN (-2))

/-- `r.optionalNumber(key, 0)`: a present value must be a finite number of at least 0. -/
def optNum : Proc where
  params := ["x"]
  locals := []
  body := IF (V "x" ==? -1) (RETURN (-1)) (IF (V "x" >=? 0) (RETURN (V "x")) (RETURN (-2)))

/-- `r.optionalObject(key)`: a present value is an object. -/
def optObj : Proc where
  params := ["x"]
  locals := []
  body := IF (V "x" ==? -1) (RETURN (-1)) (RETURN (V "x"))

/-- `encodeEntry(entry)`, writing the object `out`. -/
def encodeEntry : Cmd :=
  G "o.schemaVersion" ::= G "e.schemaVersion" ;;
  G "o.symbol" ::= G "e.symbol" ;;
  G "o.language" ::= G "e.language" ;;
  G "o.file" ::= G "e.file" ;;
  G "o.ruleId" ::= G "e.ruleId" ;;
  G "o.rule" ::= G "e.rule" ;;
  G "o.pattern" ::= G "e.pattern" ;;
  G "o.sourceHash" ::= G "e.sourceHash" ;;
  G "o.ruleHash" ::= G "e.ruleHash" ;;
  G "o.result" ::= G "e.result" ;;
  G "o.outcome" ::= G "e.outcome" ;;
  G "o.counterexample" ::= G "e.counterexample" ;;
  G "cx.inputs" ::= G "e.cx.inputs" ;;
  G "cx.regressionTest" ::= G "e.cx.regressionTest" ;;
  G "o.lane" ::= G "e.lane" ;;
  G "o.theorem" ::= G "e.theorem" ;;
  G "o.codeProofCommit" ::= G "e.codeProofCommit" ;;
  G "o.leanToolchain" ::= G "e.leanToolchain" ;;
  G "o.evidencePath" ::= G "e.evidencePath" ;;
  G "o.recordedAt" ::= G "e.recordedAt" ;;
  G "o.durationSeconds" ::= G "e.durationSeconds" ;;
  G "o.signOff" ::= G "e.signOff" ;;
  G "so.reviewer" ::= G "e.so.reviewer" ;;
  G "so.note" ::= G "e.so.note"

/-- `decodeEntry(out)`. -/
def decodeEntry : Cmd :=
  IF (G "o.schemaVersion" >? 1) (G "d.ok" ::= 0) (
    WHEN (G "o.schemaVersion" !=? 1) ("ne" ::= V "ne" + 1) ;;
    "symbol" ::= CALL "str" [G "o.symbol"] ;;
    WHEN (V "symbol" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "language" ::= CALL "oneOf" [G "o.language", 1, 3] ;;
    WHEN (V "language" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "file" ::= CALL "str" [G "o.file"] ;;
    WHEN (V "file" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "ruleId" ::= CALL "str" [G "o.ruleId"] ;;
    WHEN (V "ruleId" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "rule" ::= CALL "str" [G "o.rule"] ;;
    WHEN (V "rule" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "pattern" ::= CALL "oneOf" [G "o.pattern", 4, 9] ;;
    WHEN (V "pattern" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "sourceHash" ::= CALL "str" [G "o.sourceHash"] ;;
    WHEN (V "sourceHash" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "ruleHash" ::= CALL "str" [G "o.ruleHash"] ;;
    WHEN (V "ruleHash" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "result" ::= CALL "oneOf" [G "o.result", 10, 12] ;;
    WHEN (V "result" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "outcome" ::= CALL "str" [G "o.outcome"] ;;
    WHEN (V "outcome" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "lane" ::= CALL "oneOf" [G "o.lane", 13, 14] ;;
    WHEN (V "lane" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "theorem" ::= CALL "optStr" [G "o.theorem"] ;;
    WHEN (V "theorem" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "codeProofCommit" ::= CALL "str" [G "o.codeProofCommit"] ;;
    WHEN (V "codeProofCommit" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "leanToolchain" ::= CALL "str" [G "o.leanToolchain"] ;;
    WHEN (V "leanToolchain" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "evidencePath" ::= CALL "str" [G "o.evidencePath"] ;;
    WHEN (V "evidencePath" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "recordedAt" ::= CALL "str" [G "o.recordedAt"] ;;
    WHEN (V "recordedAt" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "durationSeconds" ::= CALL "optNum" [G "o.durationSeconds"] ;;
    WHEN (V "durationSeconds" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "cxValue" ::= CALL "optObj" [G "o.counterexample"] ;;
    WHEN (V "cxValue" ==? -2) ("ne" ::= V "ne" + 1) ;;
    "signOffValue" ::= CALL "optObj" [G "o.signOff"] ;;
    WHEN (V "signOffValue" ==? -2) ("ne" ::= V "ne" + 1) ;;
    -- counterexample: -1 undefined, 0 err, 1 ok (decodeCounterexample)
    IF (V "cxValue" ==? -1) ("cx" ::= -1) (
      "cxInputs" ::= CALL "str" [G "cx.inputs"] ;;
      WHEN (V "cxInputs" ==? -2) ("cxErrors" ::= V "cxErrors" + 1) ;;
      "cxRegressionTest" ::= CALL "optStr" [G "cx.regressionTest"] ;;
      WHEN (V "cxRegressionTest" ==? -2) ("cxErrors" ::= V "cxErrors" + 1) ;;
      IF (V "cxInputs" <? 0 ||? V "cxErrors" >? 0) ("cx" ::= 0) ("cx" ::= 1)) ;;
    -- signOff, likewise (decodeSignOff)
    IF (V "signOffValue" ==? -1) ("so" ::= -1) (
      "soReviewer" ::= CALL "str" [G "so.reviewer"] ;;
      WHEN (V "soReviewer" ==? -2) ("soErrors" ::= V "soErrors" + 1) ;;
      "soNote" ::= CALL "optStr" [G "so.note"] ;;
      WHEN (V "soNote" ==? -2) ("soErrors" ::= V "soErrors" + 1) ;;
      IF (V "soReviewer" <? 0 ||? V "soErrors" >? 0) ("so" ::= 0) ("so" ::= 1)) ;;
    WHEN (V "cx" ==? 0) ("ne" ::= V "ne" + V "cxErrors") ;;
    WHEN (V "so" ==? 0) ("ne" ::= V "ne" + V "soErrors") ;;
    IF (V "ne" >? 0 ||? V "symbol" <? 0 ||? V "language" <? 0 ||? V "file" <? 0 ||?
        V "ruleId" <? 0 ||? V "rule" <? 0 ||? V "pattern" <? 0 ||? V "sourceHash" <? 0 ||?
        V "ruleHash" <? 0 ||? V "result" <? 0 ||? V "outcome" <? 0 ||? V "lane" <? 0 ||?
        V "codeProofCommit" <? 0 ||? V "leanToolchain" <? 0 ||? V "evidencePath" <? 0 ||?
        V "recordedAt" <? 0)
      (G "d.ok" ::= 0)
      (G "d.ok" ::= 1 ;;
        G "d.schemaVersion" ::= 1 ;;
        G "d.symbol" ::= V "symbol" ;;
        G "d.language" ::= V "language" ;;
        G "d.file" ::= V "file" ;;
        G "d.ruleId" ::= V "ruleId" ;;
        G "d.rule" ::= V "rule" ;;
        G "d.pattern" ::= V "pattern" ;;
        G "d.sourceHash" ::= V "sourceHash" ;;
        G "d.ruleHash" ::= V "ruleHash" ;;
        G "d.result" ::= V "result" ;;
        G "d.outcome" ::= V "outcome" ;;
        G "d.counterexample" ::= V "cx" ;;
        G "d.cx.inputs" ::= V "cxInputs" ;;
        G "d.cx.regressionTest" ::= V "cxRegressionTest" ;;
        G "d.lane" ::= V "lane" ;;
        G "d.theorem" ::= V "theorem" ;;
        G "d.codeProofCommit" ::= V "codeProofCommit" ;;
        G "d.leanToolchain" ::= V "leanToolchain" ;;
        G "d.evidencePath" ::= V "evidencePath" ;;
        G "d.recordedAt" ::= V "recordedAt" ;;
        G "d.durationSeconds" ::= V "durationSeconds" ;;
        G "d.signOff" ::= V "so" ;;
        G "d.so.reviewer" ::= V "soReviewer" ;;
        G "d.so.note" ::= V "soNote"))

def main : Proc where
  params := []
  locals := ["ne", "symbol", "language", "file", "ruleId", "rule", "pattern", "sourceHash",
    "ruleHash", "result", "outcome", "lane", "theorem", "codeProofCommit", "leanToolchain",
    "evidencePath", "recordedAt", "durationSeconds", "cxValue", "signOffValue", "cx", "cxInputs",
    "cxRegressionTest", "cxErrors", "so", "soReviewer", "soNote", "soErrors"]
  body := encodeEntry ;; decodeEntry

def entryNames : List GVar := ["e.schemaVersion", "e.symbol", "e.language", "e.file",
  "e.ruleId", "e.rule", "e.pattern", "e.sourceHash", "e.ruleHash", "e.result", "e.outcome",
  "e.counterexample", "e.cx.inputs", "e.cx.regressionTest", "e.lane", "e.theorem",
  "e.codeProofCommit", "e.leanToolchain", "e.evidencePath", "e.recordedAt",
  "e.durationSeconds", "e.signOff", "e.so.reviewer", "e.so.note"]

def objectNames : List GVar := ["o.schemaVersion", "o.symbol", "o.language", "o.file",
  "o.ruleId", "o.rule", "o.pattern", "o.sourceHash", "o.ruleHash", "o.result", "o.outcome",
  "o.counterexample", "cx.inputs", "cx.regressionTest", "o.lane", "o.theorem",
  "o.codeProofCommit", "o.leanToolchain", "o.evidencePath", "o.recordedAt",
  "o.durationSeconds", "o.signOff", "so.reviewer", "so.note"]

def decodedNames : List GVar := ["d.schemaVersion", "d.symbol", "d.language", "d.file",
  "d.ruleId", "d.rule", "d.pattern", "d.sourceHash", "d.ruleHash", "d.result", "d.outcome",
  "d.counterexample", "d.cx.inputs", "d.cx.regressionTest", "d.lane", "d.theorem",
  "d.codeProofCommit", "d.leanToolchain", "d.evidencePath", "d.recordedAt",
  "d.durationSeconds", "d.signOff", "d.so.reviewer", "d.so.note"]

def prog : Program where
  ints := entryNames ++ objectNames ++ (("d.ok" : GVar) :: decodedNames)
  arrays := []
  procs := [("main", main), ("str", str), ("optStr", optStr), ("oneOf", oneOf),
    ("optNum", optNum), ("optObj", optObj)]
  main := "main"

example : checkProgram prog = true := by decide +kernel

/-! ## Specification

Rule: "Decoding an encoded entry returns the original entry".
`Assumes: the entry is well formed: non-empty strings, a known language,
pattern, result and lane, and schemaVersion 1`; `Assumes: a duration, when
present, is a finite number of at least 0`.

`pre`: `schemaVersion` is 1; every string, nested ones included, is
non-empty (at least 1); `language`, `pattern`, `result` and `lane` are
allowed values; an optional field is absent (-1) or well formed; a duration
is at least 0.  `post`: decoding succeeds, and the decoded entry has every
field of the original with the same value, and no other: each optional
field, nested ones included, is absent exactly when it is absent in the
original. -/

def spec : Spec where
  pre := fun σ =>
    σ.gv "e.schemaVersion" = 1 ∧ 1 ≤ σ.gv "e.symbol" ∧
    1 ≤ σ.gv "e.language" ∧ σ.gv "e.language" ≤ 3 ∧ 1 ≤ σ.gv "e.file" ∧
    1 ≤ σ.gv "e.ruleId" ∧ 1 ≤ σ.gv "e.rule" ∧
    4 ≤ σ.gv "e.pattern" ∧ σ.gv "e.pattern" ≤ 9 ∧
    1 ≤ σ.gv "e.sourceHash" ∧ 1 ≤ σ.gv "e.ruleHash" ∧
    10 ≤ σ.gv "e.result" ∧ σ.gv "e.result" ≤ 12 ∧ 1 ≤ σ.gv "e.outcome" ∧
    (σ.gv "e.counterexample" = -1 ∨
      (σ.gv "e.counterexample" = 1 ∧ 1 ≤ σ.gv "e.cx.inputs" ∧
        (σ.gv "e.cx.regressionTest" = -1 ∨ 1 ≤ σ.gv "e.cx.regressionTest"))) ∧
    13 ≤ σ.gv "e.lane" ∧ σ.gv "e.lane" ≤ 14 ∧
    (σ.gv "e.theorem" = -1 ∨ 1 ≤ σ.gv "e.theorem") ∧
    1 ≤ σ.gv "e.codeProofCommit" ∧ 1 ≤ σ.gv "e.leanToolchain" ∧
    1 ≤ σ.gv "e.evidencePath" ∧ 1 ≤ σ.gv "e.recordedAt" ∧
    (σ.gv "e.durationSeconds" = -1 ∨ 0 ≤ σ.gv "e.durationSeconds") ∧
    (σ.gv "e.signOff" = -1 ∨
      (σ.gv "e.signOff" = 1 ∧ 1 ≤ σ.gv "e.so.reviewer" ∧
        (σ.gv "e.so.note" = -1 ∨ 1 ≤ σ.gv "e.so.note")))
  post := fun σ e =>
    e.state.gv "d.ok" = 1 ∧
    e.state.gv "d.schemaVersion" = σ.gv "e.schemaVersion" ∧
    e.state.gv "d.symbol" = σ.gv "e.symbol" ∧
    e.state.gv "d.language" = σ.gv "e.language" ∧
    e.state.gv "d.file" = σ.gv "e.file" ∧
    e.state.gv "d.ruleId" = σ.gv "e.ruleId" ∧
    e.state.gv "d.rule" = σ.gv "e.rule" ∧
    e.state.gv "d.pattern" = σ.gv "e.pattern" ∧
    e.state.gv "d.sourceHash" = σ.gv "e.sourceHash" ∧
    e.state.gv "d.ruleHash" = σ.gv "e.ruleHash" ∧
    e.state.gv "d.result" = σ.gv "e.result" ∧
    e.state.gv "d.outcome" = σ.gv "e.outcome" ∧
    e.state.gv "d.counterexample" = σ.gv "e.counterexample" ∧
    (σ.gv "e.counterexample" = 1 →
      e.state.gv "d.cx.inputs" = σ.gv "e.cx.inputs" ∧
      e.state.gv "d.cx.regressionTest" = σ.gv "e.cx.regressionTest") ∧
    e.state.gv "d.lane" = σ.gv "e.lane" ∧
    e.state.gv "d.theorem" = σ.gv "e.theorem" ∧
    e.state.gv "d.codeProofCommit" = σ.gv "e.codeProofCommit" ∧
    e.state.gv "d.leanToolchain" = σ.gv "e.leanToolchain" ∧
    e.state.gv "d.evidencePath" = σ.gv "e.evidencePath" ∧
    e.state.gv "d.recordedAt" = σ.gv "e.recordedAt" ∧
    e.state.gv "d.durationSeconds" = σ.gv "e.durationSeconds" ∧
    e.state.gv "d.signOff" = σ.gv "e.signOff" ∧
    (σ.gv "e.signOff" = 1 →
      e.state.gv "d.so.reviewer" = σ.gv "e.so.reviewer" ∧
      e.state.gv "d.so.note" = σ.gv "e.so.note")

instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def fmt (xs : List Int) : String := "[" ++ " ".intercalate (xs.map toString) ++ "]"

/-- The decoded entry as the driver prints it: `_` for the fields of an absent
    counterexample or signOff. -/
def decoded (s : State) : String :=
  let v (g : GVar) : String := toString (s.gv g)
  let cx := s.gv "d.counterexample" = 1
  let so := s.gv "d.signOff" = 1
  " ".intercalate (["ok", v "d.schemaVersion", v "d.symbol", v "d.language", v "d.file",
    v "d.ruleId", v "d.rule", v "d.pattern", v "d.sourceHash", v "d.ruleHash", v "d.result",
    v "d.outcome", v "d.counterexample", if cx then v "d.cx.inputs" else "_",
    if cx then v "d.cx.regressionTest" else "_", v "d.lane", v "d.theorem",
    v "d.codeProofCommit", v "d.leanToolchain", v "d.evidencePath", v "d.recordedAt",
    v "d.durationSeconds", v "d.signOff", if so then v "d.so.reviewer" else "_",
    if so then v "d.so.note" else "_"])

/-- One case: the 24 values of `entryNames`. -/
def runCase (xs : List Int) : String :=
  let gvals : List (GVar × Int) := entryNames.zip xs
  let contents : List (GAVar × Array Int) := []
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

end Leadline.EntryRoundTrip
