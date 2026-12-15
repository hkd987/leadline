/-
Leadline dogfood run: `encodeEntry` and `decodeEntry` in `packages/core/src/entry.ts`
(copied unchanged as `entry.ts`, with the `reader` it uses from `json.ts`), against the
rule "Decoding an encoded entry returns the original entry" (pattern: round-trip).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.EntryRoundTrip

open LHL LHL.WP LHL.Interp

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

/-! ## Checks against the tests

The rule's scenarios: a proved entry for "calculateFee" (theorem present, no
counterexample) and a refuted entry for "slot" with the counterexample
"slot('n2')" decode to themselves.  Also: every optional field present;
an empty string, a language outside `LANGUAGES`, a negative duration, an
empty nested string and `schemaVersion` 0 or 2 are errors.  `post` accepts a
faithful decoding and rejects one that drops the counterexample. -/

def input (vs : List Int) : State := mkEntry prog (vals (entryNames.zip vs)) (arrs [])

/-- `d.ok`, then the decoded fields, after running `main`; `none` on a fault. -/
def result (vs : List Int) : Option (List Int) :=
  match runMain prog 5000 (input vs) [] with
  | .done (.ok e, _) => some (e.state.gv "d.ok" :: decodedNames.map e.state.gv)
  | _ => none

/-- "calculateFee": typescript, bounds, proved, breeze; theorem present. -/
def proved : List Int :=
  [1, 15, 1, 16, 17, 18, 4, 19, 20, 10, 21, -1, 0, 0, 13, 22, 23, 24, 25, 26, -1, -1, 0, 0]

/-- "slot": refuted, with the counterexample "slot('n2')" (no regression test). -/
def refuted : List Int :=
  [1, 27, 1, 28, 17, 18, 4, 19, 20, 11, 29, 1, 30, -1, 13, 31, 23, 24, 25, 26, -1, -1, 0, 0]

/-- Every optional field present. -/
def full : List Int :=
  [1, 27, 3, 28, 17, 18, 9, 19, 20, 12, 29, 1, 30, 32, 14, 31, 23, 24, 25, 26, 7, 1, 33, 34]

example : result proved = some (1 :: proved) := by decide
example : result refuted = some (1 :: refuted) := by decide
example : result full = some (1 :: full) := by decide
example : (result (full.set 1 0)).map (·.headD 9) = some 0 := by decide
example : (result (full.set 2 4)).map (·.headD 9) = some 0 := by decide
example : (result (full.set 20 (-2))).map (·.headD 9) = some 0 := by decide
example : (result (full.set 12 0)).map (·.headD 9) = some 0 := by decide
example : (result (full.set 23 0)).map (·.headD 9) = some 0 := by decide
example : (result (full.set 0 0)).map (·.headD 9) = some 0 := by decide
example : (result (full.set 0 2)).map (·.headD 9) = some 0 := by decide

def final (vs ds : List Int) : State :=
  (decodedNames.zip ds).foldl (fun σ (g, v) => σ.updGVar g v) ((input vs).updGVar "d.ok" 1)

example : spec.post (input refuted) (.ok (final refuted refuted)) := by
  simp only [spec]; decide
example : ¬ spec.post (input refuted) (.ok (final refuted (refuted.set 11 (-1)))) := by
  simp only [spec]; decide

/-! ## Proof

Each reader's contract: globals unchanged, and on a well-formed value it returns the value.
`main` is cut after `encodeEntry` (`Encoded`: the object holds the entry's fields), then
`decodeEntry` runs straight through, one field at a time (`field_step`): the reader returns
the field and its error check is false.  Only the presence of `counterexample` and `signOff`
splits the paths. -/

def strSpec : Contract :=
  .returning (fun _ => True) fun i v γ' => γ' = i.1 ∧ (1 ≤ i.2.headD 0 → v = i.2.headD 0)

def optStrSpec : Contract :=
  .returning (fun _ => True) fun i v γ' =>
    γ' = i.1 ∧ (i.2.headD 0 = -1 ∨ 1 ≤ i.2.headD 0 → v = i.2.headD 0)

def oneOfSpec : Contract :=
  .returning (fun _ => True) fun i v γ' =>
    γ' = i.1 ∧ (i.2.getD 1 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ i.2.getD 2 0 → v = i.2.headD 0)

def optNumSpec : Contract :=
  .returning (fun _ => True) fun i v γ' => γ' = i.1 ∧ (-1 ≤ i.2.headD 0 → v = i.2.headD 0)

def optObjSpec : Contract :=
  .returning (fun _ => True) fun i v γ' => γ' = i.1 ∧ v = i.2.headD 0

def specs : List (PName × Contract) :=
  [("str", strSpec), ("optStr", optStrSpec), ("oneOf", oneOfSpec), ("optNum", optNumSpec),
    ("optObj", optObjSpec)]

theorem body_str : ProcWp (specContracts prog.table specs) strSpec prog.table "str" := by
  refine ⟨str, rfl, fun ⟨γ, vs⟩ hlen _ => ?_⟩
  match vs, hlen with
  | [x], _ =>
    simp only [str, strSpec]
    iterate 2
      all_goals (try wp_if_core h)
    all_goals (try wp_steps)
    all_goals (try simp only [Contract.returning])
    all_goals (try wp_eval)
    all_goals (try and_intros)
    all_goals first | rfl | trivial | omega | (intro hh; omega)

theorem body_optStr : ProcWp (specContracts prog.table specs) optStrSpec prog.table "optStr" := by
  refine ⟨optStr, rfl, fun ⟨γ, vs⟩ hlen _ => ?_⟩
  match vs, hlen with
  | [x], _ =>
    simp only [optStr, optStrSpec]
    iterate 2
      all_goals (try wp_if_core h)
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
    all_goals (try wp_if_core h)
    all_goals (try wp_steps)
    all_goals (try simp only [Contract.returning])
    all_goals (try wp_eval)
    all_goals (try and_intros)
    all_goals first | rfl | trivial | omega | (intro hh; omega)

theorem body_optNum : ProcWp (specContracts prog.table specs) optNumSpec prog.table "optNum" := by
  refine ⟨optNum, rfl, fun ⟨γ, vs⟩ hlen _ => ?_⟩
  match vs, hlen with
  | [x], _ =>
    simp only [optNum, optNumSpec]
    iterate 2
      all_goals (try wp_if_core h)
    all_goals (try wp_steps)
    all_goals (try simp only [Contract.returning])
    all_goals (try wp_eval)
    all_goals (try and_intros)
    all_goals first | rfl | trivial | omega | (intro hh; omega)

theorem body_optObj : ProcWp (specContracts prog.table specs) optObjSpec prog.table "optObj" := by
  refine ⟨optObj, rfl, fun ⟨γ, vs⟩ hlen _ => ?_⟩
  match vs, hlen with
  | [x], _ =>
    simp only [optObj, optObjSpec]
    all_goals (try wp_if_core h)
    all_goals (try wp_steps)
    all_goals (try simp only [Contract.returning])
    all_goals (try wp_eval)
    all_goals (try and_intros)
    all_goals first | rfl | trivial | omega | (intro hh; omega)

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_str
  · split at hs
    · cases hs; subst_vars; exact body_optStr
    · split at hs
      · cases hs; subst_vars; exact body_oneOf
      · split at hs
        · cases hs; subst_vars; exact body_optNum
        · split at hs
          · cases hs; subst_vars; exact body_optObj
          · cases hs

theorem hs_str : specOf specs "str" = some strSpec := rfl
theorem hs_optStr : specOf specs "optStr" = some optStrSpec := rfl
theorem hs_oneOf : specOf specs "oneOf" = some oneOfSpec := rfl
theorem hs_optNum : specOf specs "optNum" = some optNumSpec := rfl
theorem hs_optObj : specOf specs "optObj" = some optObjSpec := rfl
theorem hp_str : prog.table "str" = some str := rfl
theorem hp_optStr : prog.table "optStr" = some optStr := rfl
theorem hp_oneOf : prog.table "oneOf" = some oneOf := rfl
theorem hp_optNum : prog.table "optNum" = some optNum := rfl
theorem hp_optObj : prog.table "optObj" = some optObj := rfl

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

/-- One field of `decodeEntry`: read it, then its error check. -/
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

/-- After `encodeEntry`: the object holds the entry's fields; the locals are untouched. -/
def Encoded (g : GVar → Int) (τ : State) : Prop :=
  τ.loc = (fun _ => 0) ∧
  τ.glob.vars "o.schemaVersion" = g "e.schemaVersion" ∧
  τ.glob.vars "o.symbol" = g "e.symbol" ∧
  τ.glob.vars "o.language" = g "e.language" ∧
  τ.glob.vars "o.file" = g "e.file" ∧
  τ.glob.vars "o.ruleId" = g "e.ruleId" ∧
  τ.glob.vars "o.rule" = g "e.rule" ∧
  τ.glob.vars "o.pattern" = g "e.pattern" ∧
  τ.glob.vars "o.sourceHash" = g "e.sourceHash" ∧
  τ.glob.vars "o.ruleHash" = g "e.ruleHash" ∧
  τ.glob.vars "o.result" = g "e.result" ∧
  τ.glob.vars "o.outcome" = g "e.outcome" ∧
  τ.glob.vars "o.counterexample" = g "e.counterexample" ∧
  τ.glob.vars "cx.inputs" = g "e.cx.inputs" ∧
  τ.glob.vars "cx.regressionTest" = g "e.cx.regressionTest" ∧
  τ.glob.vars "o.lane" = g "e.lane" ∧
  τ.glob.vars "o.theorem" = g "e.theorem" ∧
  τ.glob.vars "o.codeProofCommit" = g "e.codeProofCommit" ∧
  τ.glob.vars "o.leanToolchain" = g "e.leanToolchain" ∧
  τ.glob.vars "o.evidencePath" = g "e.evidencePath" ∧
  τ.glob.vars "o.recordedAt" = g "e.recordedAt" ∧
  τ.glob.vars "o.durationSeconds" = g "e.durationSeconds" ∧
  τ.glob.vars "o.signOff" = g "e.signOff" ∧
  τ.glob.vars "so.reviewer" = g "e.so.reviewer" ∧
  τ.glob.vars "so.note" = g "e.so.note"

theorem encode_step (gv : GVar → Int) (contents : GAVar → List Int) (Q : Exit → Prop) :
    WpD prog.table (specContracts prog.table specs) encodeEntry (onOk (Encoded gv) Q)
      { glob := { vars := gv, arrs := contents }, loc := fun _ => 0 } := by
  unfold encodeEntry
  wp_steps
  simp only [onOk_ok, Encoded]
  wp_eval
  all_goals (try and_intros)
  all_goals first | rfl | trivial

/-! ## The theorem -/

set_option maxHeartbeats 4000000 in
theorem roundTrip_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  simp only [spec] at hpre
  wp_eval at hpre
  obtain ⟨hsv, hsym, hl1, hl3, hfile, hrid, hrule, hp4, hp9, hsh, hrh, hr10, hr12, houtc, hcx,
    hlane13, hlane14, hthm, hcpc, hltc, hevp, hrat, hdur, hso⟩ := hpre
  refine WpD.seq (Encoded gv) (encode_step gv contents _) fun τ hτ => ?_
  simp only [Encoded] at hτ
  -- `schemaVersion` is 1
  refine WpD.ite_false (by wp_eval [hτ, hsv]) ?_
  refine when_false (by wp_eval [hτ, hsv]) ?_
  -- each field reads back as written
  refine field_step (gv "e.symbol") [gv "e.symbol"] hs_str hp_str (by wp_eval [hτ]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 hsym⟩) (by omega) ?_
  refine field_step (gv "e.language") [gv "e.language", 1, 3] hs_oneOf hp_oneOf (by wp_eval [hτ]) rfl
    trivial (fun _ _ h => ⟨h.1, h.2 ⟨hl1, hl3⟩⟩) (by omega) ?_
  refine field_step (gv "e.file") [gv "e.file"] hs_str hp_str (by wp_eval [hτ]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 hfile⟩) (by omega) ?_
  refine field_step (gv "e.ruleId") [gv "e.ruleId"] hs_str hp_str (by wp_eval [hτ]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 hrid⟩) (by omega) ?_
  refine field_step (gv "e.rule") [gv "e.rule"] hs_str hp_str (by wp_eval [hτ]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 hrule⟩) (by omega) ?_
  refine field_step (gv "e.pattern") [gv "e.pattern", 4, 9] hs_oneOf hp_oneOf (by wp_eval [hτ]) rfl
    trivial (fun _ _ h => ⟨h.1, h.2 ⟨hp4, hp9⟩⟩) (by omega) ?_
  refine field_step (gv "e.sourceHash") [gv "e.sourceHash"] hs_str hp_str (by wp_eval [hτ]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 hsh⟩) (by omega) ?_
  refine field_step (gv "e.ruleHash") [gv "e.ruleHash"] hs_str hp_str (by wp_eval [hτ]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 hrh⟩) (by omega) ?_
  refine field_step (gv "e.result") [gv "e.result", 10, 12] hs_oneOf hp_oneOf (by wp_eval [hτ]) rfl
    trivial (fun _ _ h => ⟨h.1, h.2 ⟨hr10, hr12⟩⟩) (by omega) ?_
  refine field_step (gv "e.outcome") [gv "e.outcome"] hs_str hp_str (by wp_eval [hτ]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 houtc⟩) (by omega) ?_
  refine field_step (gv "e.lane") [gv "e.lane", 13, 14] hs_oneOf hp_oneOf (by wp_eval [hτ]) rfl
    trivial (fun _ _ h => ⟨h.1, h.2 ⟨hlane13, hlane14⟩⟩) (by omega) ?_
  refine field_step (gv "e.theorem") [gv "e.theorem"] hs_optStr hp_optStr (by wp_eval [hτ]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 hthm⟩) (by omega) ?_
  refine field_step (gv "e.codeProofCommit") [gv "e.codeProofCommit"] hs_str hp_str (by wp_eval [hτ]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 hcpc⟩) (by omega) ?_
  refine field_step (gv "e.leanToolchain") [gv "e.leanToolchain"] hs_str hp_str (by wp_eval [hτ]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 hltc⟩) (by omega) ?_
  refine field_step (gv "e.evidencePath") [gv "e.evidencePath"] hs_str hp_str (by wp_eval [hτ]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 hevp⟩) (by omega) ?_
  refine field_step (gv "e.recordedAt") [gv "e.recordedAt"] hs_str hp_str (by wp_eval [hτ]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 hrat⟩) (by omega) ?_
  refine field_step (gv "e.durationSeconds") [gv "e.durationSeconds"] hs_optNum hp_optNum
    (by wp_eval [hτ]) rfl trivial
    (fun _ _ h => ⟨h.1, h.2 (show -1 ≤ gv "e.durationSeconds" by omega)⟩) (by omega) ?_
  refine field_step (gv "e.counterexample") [gv "e.counterexample"] hs_optObj hp_optObj
    (by wp_eval [hτ]) rfl trivial (fun _ _ h => h) (by rcases hcx with h | ⟨h, -⟩ <;> omega) ?_
  refine field_step (gv "e.signOff") [gv "e.signOff"] hs_optObj hp_optObj
    (by wp_eval [hτ]) rfl trivial (fun _ _ h => h) (by rcases hso with h | ⟨h, -⟩ <;> omega) ?_
  rcases hcx with hcx0 | ⟨hcx1, hci, hcr⟩
  · -- no counterexample
    refine WpD.ite_true_seq (by wp_eval [hτ, hcx0]) ?_
    wp_step
    rcases hso with hso0 | ⟨hso1, hsr, hsn⟩
    · -- no sign-off
      refine WpD.ite_true_seq (by wp_eval [hτ, hso0]) ?_
      wp_step
      refine when_false (by wp_eval [hτ]) ?_
      refine when_false (by wp_eval [hτ]) ?_
      refine WpD.ite_false ?_ ?_
      · wp_eval [hτ]
        all_goals first | omega | (and_intros <;> omega)
      wp_steps
      simp only [spec]
      wp_eval [hτ, hsv, hcx0, hso0]
      all_goals (try and_intros)
      all_goals first
        | rfl | trivial | omega
        | (intro hh; first | trivial | omega | (exfalso; omega) | (and_intros <;> omega))
    · -- a sign-off
      refine WpD.ite_false_seq (by wp_eval [hτ, hso1]) ?_
      refine WpD.seq_assoc ?_
      refine call_step (gv "e.so.reviewer") [gv "e.so.reviewer"] hs_str hp_str (by wp_eval [hτ]) rfl
        trivial (fun _ _ h => ⟨h.1, h.2 hsr⟩) ?_
      refine WpD.seq_assoc ?_
      refine when_false (guard_ne (by omega)) ?_
      refine WpD.seq_assoc ?_
      refine call_step (gv "e.so.note") [gv "e.so.note"] hs_optStr hp_optStr (by wp_eval [hτ]) rfl
        trivial (fun _ _ h => ⟨h.1, h.2 hsn⟩) ?_
      refine WpD.seq_assoc ?_
      refine when_false (guard_ne (by omega)) ?_
      refine WpD.ite_false_seq ?_ ?_
      · wp_eval [hτ]
        all_goals first | omega | (and_intros <;> omega)
      wp_step
      refine when_false (by wp_eval [hτ]) ?_
      refine when_false (by wp_eval [hτ]) ?_
      refine WpD.ite_false ?_ ?_
      · wp_eval [hτ]
        all_goals first | omega | (and_intros <;> omega)
      wp_steps
      simp only [spec]
      wp_eval [hτ, hsv, hcx0, hso1]
      all_goals (try and_intros)
      all_goals first
        | rfl | trivial | omega
        | (intro hh; first | trivial | omega | (exfalso; omega) | (and_intros <;> omega))
  · -- a counterexample
    refine WpD.ite_false_seq (by wp_eval [hτ, hcx1]) ?_
    refine WpD.seq_assoc ?_
    refine call_step (gv "e.cx.inputs") [gv "e.cx.inputs"] hs_str hp_str (by wp_eval [hτ]) rfl
      trivial (fun _ _ h => ⟨h.1, h.2 hci⟩) ?_
    refine WpD.seq_assoc ?_
    refine when_false (guard_ne (by omega)) ?_
    refine WpD.seq_assoc ?_
    refine call_step (gv "e.cx.regressionTest") [gv "e.cx.regressionTest"] hs_optStr hp_optStr (by wp_eval [hτ]) rfl
      trivial (fun _ _ h => ⟨h.1, h.2 hcr⟩) ?_
    refine WpD.seq_assoc ?_
    refine when_false (guard_ne (by omega)) ?_
    refine WpD.ite_false_seq ?_ ?_
    · wp_eval [hτ]
      all_goals first | omega | (and_intros <;> omega)
    wp_step
    rcases hso with hso0 | ⟨hso1, hsr, hsn⟩
    · -- no sign-off
      refine WpD.ite_true_seq (by wp_eval [hτ, hso0]) ?_
      wp_step
      refine when_false (by wp_eval [hτ]) ?_
      refine when_false (by wp_eval [hτ]) ?_
      refine WpD.ite_false ?_ ?_
      · wp_eval [hτ]
        all_goals first | omega | (and_intros <;> omega)
      wp_steps
      simp only [spec]
      wp_eval [hτ, hsv, hcx1, hso0]
      all_goals (try and_intros)
      all_goals first
        | rfl | trivial | omega
        | (intro hh; first | trivial | omega | (exfalso; omega) | (and_intros <;> omega))
    · -- a sign-off
      refine WpD.ite_false_seq (by wp_eval [hτ, hso1]) ?_
      refine WpD.seq_assoc ?_
      refine call_step (gv "e.so.reviewer") [gv "e.so.reviewer"] hs_str hp_str (by wp_eval [hτ]) rfl
        trivial (fun _ _ h => ⟨h.1, h.2 hsr⟩) ?_
      refine WpD.seq_assoc ?_
      refine when_false (guard_ne (by omega)) ?_
      refine WpD.seq_assoc ?_
      refine call_step (gv "e.so.note") [gv "e.so.note"] hs_optStr hp_optStr (by wp_eval [hτ]) rfl
        trivial (fun _ _ h => ⟨h.1, h.2 hsn⟩) ?_
      refine WpD.seq_assoc ?_
      refine when_false (guard_ne (by omega)) ?_
      refine WpD.ite_false_seq ?_ ?_
      · wp_eval [hτ]
        all_goals first | omega | (and_intros <;> omega)
      wp_step
      refine when_false (by wp_eval [hτ]) ?_
      refine when_false (by wp_eval [hτ]) ?_
      refine WpD.ite_false ?_ ?_
      · wp_eval [hτ]
        all_goals first | omega | (and_intros <;> omega)
      wp_steps
      simp only [spec]
      wp_eval [hτ, hsv, hcx1, hso1]
      all_goals (try and_intros)
      all_goals first
        | rfl | trivial | omega
        | (intro hh; first | trivial | omega | (exfalso; omega) | (and_intros <;> omega))

end Leadline.EntryRoundTrip
