/-
The native-run check's encoding side for `ruleHashInput`: `prog`, `decode` and `spec`
repeated from `../Verify.lean`, run over `cases.txt` (the file named by
`DIFFTEST_CASES`) with the compiled interpreter. Not the checked file: `#eval`
is allowed here.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.Interp.Program
import LHL.Interp.Entry

namespace Leadline.RuleHashInput

open LHL LHL.Interp

def app : Proc where
  params := ["which", "a", "b", "w"]
  locals := ["i", "c"]
  body :=
    "i" ::= V "a" ;;
    WHILE (V "i" <? V "b")
      (IF (V "which" ==? 0) ("c" ::= A "src" (V "i")) ("c" ::= A "lit" (V "i")) ;;
        A "out" (V "w") ::= V "c" ;; "w" ::= V "w" + 1 ;; "i" ::= V "i" + 1) ;;
    RETURN (V "w")

def main : Proc where
  params := []
  locals := ["w", "j", "a", "b"]
  body :=
    "w" ::= CALL "app" [1, 0, 9, 0] ;;
    "a" ::= A "o" 0 ;; "b" ::= A "o" 1 ;;
    "w" ::= CALL "app" [0, V "a", V "b", V "w"] ;;
    "w" ::= CALL "app" [1, 9, 18, V "w"] ;;
    "a" ::= A "o" 1 ;; "b" ::= A "o" 2 ;;
    "w" ::= CALL "app" [0, V "a", V "b", V "w"] ;;
    "j" ::= 0 ;;
    WHILE (V "j" <? G "nal")
      ("w" ::= CALL "app" [1, 18, 19, V "w"] ;;
        "a" ::= A "o" (V "j" + 2) ;; "b" ::= A "o" (V "j" + 3) ;;
        "w" ::= CALL "app" [0, V "a", V "b", V "w"] ;;
        "j" ::= V "j" + 1) ;;
    "w" ::= CALL "app" [1, 19, 26, V "w"] ;;
    "a" ::= A "o" (G "nal" + 2) ;; "b" ::= A "o" (G "nal" + 3) ;;
    "w" ::= CALL "app" [0, V "a", V "b", V "w"] ;;
    "j" ::= 0 ;;
    WHILE (V "j" <? G "nas")
      ("w" ::= CALL "app" [1, 26, 36, V "w"] ;;
        "a" ::= A "o" (G "nal" + 3 + V "j") ;; "b" ::= A "o" (G "nal" + 4 + V "j") ;;
        "w" ::= CALL "app" [0, V "a", V "b", V "w"] ;;
        "j" ::= V "j" + 1) ;;
    G "m" ::= V "w"

def prog : Program where
  ints := ["nsrc", "nal", "nas", "cap", "m"]
  arrays := [("src", G "nsrc"), ("o", G "nal" + G "nas" + 4), ("lit", 36), ("out", G "cap")]
  procs := [("main", main), ("app", app)]
  main := "main"

def codes (s : String) : List Int := s.toList.map (fun c => (c.toNat : Int))

def litPat : List Int := codes "pattern: "
def litPro : List Int := 10 :: codes "proves: "
def litSp : List Int := [32]
def litRule : List Int := 10 :: codes "rule: "
def litAs : List Int := 10 :: codes "assumes: "
def LIT : List Int := litPat ++ litPro ++ litSp ++ litRule ++ litAs

/-- `l[a..b)`. -/
def slice (l : List Int) (a b : Int) : List Int := (l.drop a.toNat).take (b - a).toNat

/-- Input string `j`: `src[o[j]..o[j + 1])`. -/
def str (σ : State) (j : Nat) : List Int :=
  slice (σ.arr "src") ((σ.arr "o")[j]?.getD 0) ((σ.arr "o")[j + 1]?.getD 0)

def nal (σ : State) : Nat := (σ.gv "nal").toNat
def nas (σ : State) : Nat := (σ.gv "nas").toNat

def alsoProves (σ : State) : List (List Int) := (List.range (nal σ)).map (fun j => str σ (j + 2))
def assumes (σ : State) : List (List Int) := (List.range (nas σ)).map (fun j => str σ (nal σ + 3 + j))

/-- `xs` split at every `c`, as `split(c)` does. -/
def splitAt (c : Int) : List Int → List (List Int)
  | [] => [[]]
  | x :: xs =>
    let r := splitAt c xs
    if x = c then [] :: r else (x :: r.headD []) :: r.tail

/-- `l` without the prefix `p`, or `none` if `l` does not start with `p`. -/
def strip : List Int → List Int → Option (List Int)
  | [], l => some l
  | c :: cs, l => l.head?.bind fun x => if c = x then strip cs l.tail else none

def stripAll (p : List Int) : List (List Int) → Option (List (List Int))
  | [] => some []
  | l :: ls => (strip p l).bind fun a => (stripAll p ls).map fun as => a :: as

/-- The harness's reading of a hash input: pattern, symbols, text and Assumes lines. -/
def decode (xs : List Int) : Option (List Int × List (List Int) × List Int × List (List Int)) :=
  let ls := splitAt 10 xs
  ls.head?.bind fun l0 => ls.tail.head?.bind fun l1 => ls.tail.tail.head?.bind fun l2 =>
    (strip (codes "pattern: ") l0).bind fun p => (strip (codes "proves: ") l1).bind fun s =>
      (strip (codes "rule: ") l2).bind fun t =>
        (stripAll (codes "assumes: ") ls.tail.tail.tail).map fun as => (p, splitAt 32 s, t, as)

/-- `l` holds no unit `c`. -/
abbrev NoUnit (c : Int) (l : List Int) : Prop := ∀ x ∈ l, x ≠ c

def spec : Spec where
  pre := fun σ =>
    0 ≤ σ.gv "nsrc" ∧ 0 ≤ σ.gv "nal" ∧ 0 ≤ σ.gv "nas" ∧ σ.arr "lit" = LIT ∧
    (∀ k : Nat, k < (σ.arr "o").length → ∀ j : Nat, j ≤ k →
      0 ≤ (σ.arr "o")[j]?.getD 0 ∧ (σ.arr "o")[j]?.getD 0 ≤ (σ.arr "o")[k]?.getD 0 ∧
        (σ.arr "o")[k]?.getD 0 ≤ σ.gv "nsrc") ∧
    25 + ((σ.arr "o")[nal σ + nas σ + 3]?.getD 0 - (σ.arr "o")[0]?.getD 0) + σ.gv "nal" +
      10 * σ.gv "nas" ≤ σ.gv "cap" ∧
    NoUnit 10 (str σ 0) ∧
    (∀ j : Nat, j ≤ nal σ → NoUnit 10 (str σ (j + 1)) ∧ NoUnit 32 (str σ (j + 1))) ∧
    (∀ j : Nat, j ≤ nas σ → NoUnit 10 (str σ (nal σ + 2 + j)))
  post := fun σ e =>
    decode ((e.state.arr "out").take (e.state.gv "m").toNat) =
      some (str σ 0, str σ 1 :: alsoProves σ, str σ (nal σ + 2), assumes σ)


instance (σ : State) : Decidable (spec.pre σ) := by unfold spec; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by
  unfold spec; exact inferInstance

def units (xs : List Int) : String := ",".intercalate (xs.map toString)
def many (xss : List (List Int)) : String := s!"{xss.length}:" ++ ";".intercalate (xss.map units)

def reading (out : List Int) : String :=
  match decode out with
  | some (p, s, t, a) => s!"dec=p:{units p}/s:{many s}/t:{units t}/a:{many a}"
  | none => "dec=none"

def nums (part : String) : List Int := (part.splitOn " ").filterMap String.toInt?

/-- One case: the raw line `l`, with `nal`, `nas` and the strings `strs`. -/
def runCase (l : String) (nal nas : Nat) (strs : List (List Int)) : String :=
  let src := strs.flatten
  let o := (List.range (strs.length + 1)).map (fun k => (((strs.take k).flatten.length : Nat) : Int))
  let gvals : List (GVar × Int) := [("nsrc", src.length), ("nal", nal), ("nas", nas),
    ("cap", 25 + src.length + nal + 10 * nas)]
  let contents : List (GAVar × Array Int) := [("src", src.toArray), ("o", o.toArray), ("lit", LIT.toArray)]
  let σ := (entryState prog gvals contents).toState
  let inp := s!"[{l}]"
  match prog.exec 1000000 gvals contents with
  | .done (.ok e, _) =>
      let e := e.toExit
      let sp := if decide (spec.pre σ) then
          (if decide (spec.post σ e) then "pre, post hold" else "post FAILS")
        else "pre fails"
      let out := (e.state.arr "out").take (e.state.gv "m").toNat
      s!"{inp} => out={units out} {reading out} | spec: {sp}"
  | .done (.error _, _) => s!"{inp} => FAULT | spec: no final state"
  | _ => s!"{inp} => NOFUEL | spec: no final state"

def runAll : IO Unit := do
  let path ← IO.getEnv "DIFFTEST_CASES"
  let s ← IO.FS.readFile (path.getD "cases.txt")
  for l in (s.splitOn "\n").dropLast do
    unless l.startsWith "#" do
      match l.splitOn "|" with
      | head :: fields =>
        match nums head with
        | [nal, nas] =>
          if fields.length == nal.toNat + nas.toNat + 3 then
            IO.println (runCase l nal.toNat nas.toNat (fields.map nums))
          else IO.println s!"[{l}] => BADCASE | spec: no final state"
        | _ => IO.println s!"[{l}] => BADCASE | spec: no final state"
      | [] => IO.println s!"[{l}] => BADCASE | spec: no final state"

#eval runAll

end Leadline.RuleHashInput
