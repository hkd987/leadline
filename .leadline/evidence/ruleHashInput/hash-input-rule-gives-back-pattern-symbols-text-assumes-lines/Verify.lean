/-
Rule "The hash input of a rule gives back its pattern, symbols, text and Assumes
lines" (pattern `round-trip`) for `ruleHashInput` in `packages/core/src/gherkin.ts`:
splitting the hash input at its line breaks, stripping each line's prefix and
splitting the symbols at their spaces gives back the pattern, the symbols, the
text and the Assumes lines.
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.RuleHashInput

open LHL LHL.WP LHL.Interp

/-! ## Encoding

A string is a sequence of UTF-16 code units.  `ruleHashInput` reads five fields
of the rule: `pattern`, `symbol`, `alsoProves` (a list), `text` and `assumes` (a
list).  All their strings lie one after the other in the global array `src`
(length `nsrc`): string `j` is `src[o[j]..o[j + 1])`, where `o` holds
`nal + nas + 4` offsets.  String 0 is the pattern, 1 the symbol, `2 .. nal + 1`
the `nal` strings of `alsoProves`, `nal + 2` the text and `nal + 3 ..` the
`nas` Assumes lines.

The four line prefixes and the two separators are string literals in the
source; they are the global array `lit`, which `pre` fixes to their code units:
`"pattern: "` at `0..9`, `"\nproves: "` at `9..18`, `" "` at `18..19`,
`"\nrule: "` at `19..26` and `"\nassumes: "` at `26..36`.

`app(which, a, b, w)` appends `src[a..b)` (`which = 0`) or `lit[a..b)`
(`which = 1`) to the output array `out` at `w` and returns the new end.

`[l0, l1, l2, ...ls].join('\n')` is `l0`, then `'\n' + l` for each further
line, and `[symbol, ...alsoProves].join(' ')` is `symbol`, then `' ' + s` for
each further symbol: the harness `main` is the body of `ruleHashInput` written
that way, appending each `'\n'` together with the next line's prefix.  The
returned string is `out[0..m)`.  `out` has length `cap`, which `pre` makes at
least the result's length. -/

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

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "The hash input of a rule gives back its pattern, symbols, text and Assumes
lines" (`round-trip`).  `Assumes: each symbol is non-empty and holds no white
space`; `Assumes: the rule text and the Assumes lines hold no line break`.

The harness reads the hash input back (`decode`): it splits it at every line
break (10), strips `"pattern: "`, `"proves: "` and `"rule: "` from the first
three lines and `"assumes: "` from each further one, and splits the symbols at
every space (32).

`pre`: the offsets are within `src` and in order, `lit` holds the literals,
`out` is long enough, the pattern, the text and the Assumes lines hold no 10,
and the symbols hold no 10 and no 32.  This asks less than the Assumes lines: a
symbol may be empty and hold white space other than these two, and no pattern
holds a 10 (every `Pattern` is a lowercase word).  `post`: `decode` of
`out[0..m)` gives back the pattern, `[symbol, ...alsoProves]`, the text and
the Assumes lines. -/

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

/-! ## Checks against the tests

The unit test: the rule "Fee is never negative and never exceeds the cap"
proving `calculateFee` with pattern `bounds` and one Assumes line gives
"pattern: bounds\nproves: calculateFee\nrule: Fee is never negative and never
exceeds the cap\nassumes: balance is zero or greater", which reads back.  The
scenario: rewording the text changes the hash input.  Also: several symbols and
Assumes lines, and none.  `post` accepts the unit test's result and rejects one
with a symbol changed. -/

/-- The entry state for the strings `p`, `syms` (at least one), `t` and `asms`. -/
def mkInput (p : List Int) (syms : List (List Int)) (t : List Int) (asms : List (List Int)) : State :=
  let strs := [p] ++ syms ++ [t] ++ asms
  let src := strs.flatten
  let o := (List.range (strs.length + 1)).map (fun k => (((strs.take k).flatten.length : Nat) : Int))
  mkEntry prog
    (vals [("nsrc", src.length), ("nal", (syms.length : Int) - 1), ("nas", asms.length),
      ("cap", 25 + src.length + ((syms.length : Int) - 1) + 10 * asms.length)])
    (arrs [("src", src), ("o", o), ("lit", LIT)])

/-- `out[0..m)` after running `main`, or `none` on a fault. -/
def result (σ : State) : Option (List Int) :=
  match runMain prog 20000 σ [] with
  | .done (.ok e, _) => some ((e.state.arr "out").take (e.state.gv "m").toNat)
  | _ => none

def unitIn : State :=
  mkInput (codes "bounds") [codes "calculateFee"]
    (codes "Fee is never negative and never exceeds the cap") [codes "balance is zero or greater"]
def unitOut : List Int :=
  codes "pattern: bounds\nproves: calculateFee\nrule: Fee is never negative and never exceeds the cap\nassumes: balance is zero or greater"

set_option maxRecDepth 100000 in
example : result unitIn = some unitOut := by decide
set_option maxRecDepth 100000 in
example : decode unitOut = some (codes "bounds", [codes "calculateFee"],
    codes "Fee is never negative and never exceeds the cap", [codes "balance is zero or greater"]) := by
  decide
example : result (mkInput (codes "bounds") [codes "f"] (codes "The fee is never negative") []) ≠
    result (mkInput (codes "bounds") [codes "f"] (codes "The fee is never below zero") []) := by decide
example : result (mkInput (codes "round-trip") [codes "enc", codes "dec"] (codes "r") [codes "a", codes "b"]) =
    some (codes "pattern: round-trip\nproves: enc dec\nrule: r\nassumes: a\nassumes: b") := by decide
example : result (mkInput [] [[]] [] []) = some (codes "pattern: \nproves: \nrule: ") := by decide
example : decode (codes "pattern: \nproves: \nrule: ") = some ([], [[]], [], []) := by decide

set_option maxRecDepth 100000 in
example : spec.pre unitIn := by simp only [spec]; decide
set_option maxRecDepth 100000 in
example : spec.post unitIn (.ok ((unitIn.updGVar "m" unitOut.length).updArr "out" unitOut)) := by
  simp only [spec]; decide
set_option maxRecDepth 100000 in
example : ¬ spec.post unitIn (.ok ((unitIn.updGVar "m" unitOut.length).updArr "out"
    (codes "pattern: bounds\nproves: calculateFees\nrule: Fee is never negative and never exceeds the cap\nassumes: balance is zero or greater"))) := by
  simp only [spec]; decide

/-! ## Proof -/

/-! ### Lists -/

theorem take_set_succ (l : List Int) (k : Nat) (c : Int) (hk : k < l.length) :
    (l.set k c).take (k + 1) = l.take k ++ [c] := by
  rw [List.take_succ, List.take_set, List.set_eq_of_length_le (by simp only [List.length_take]; omega), List.getElem?_set_self hk]
  rfl

theorem slice_succ (l : List Int) (a i : Int) (ha : 0 ≤ a) (hai : a ≤ i) (hi : i.toNat < l.length) :
    slice l a (i + 1) = slice l a i ++ [l[i.toNat]?.getD 0] := by
  unfold slice
  rw [show (i + 1 - a).toNat = (i - a).toNat + 1 by omega, List.take_succ, List.getElem?_drop,
    show a.toNat + (i - a).toNat = i.toNat by omega, List.getElem?_eq_getElem hi]
  rfl

theorem slice_self (l : List Int) (a : Int) : slice l a a = [] := by simp [slice]

theorem noUnit_append {c : Int} {a b : List Int} (ha : NoUnit c a) (hb : NoUnit c b) :
    NoUnit c (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem noUnit_cons {c x : Int} {a : List Int} (hx : x ≠ c) (ha : NoUnit c a) : NoUnit c (x :: a) := by
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · exact h ▸ hx
  · exact ha y h

theorem noUnit_flatten {c : Int} {bs : List (List Int)} (h : ∀ b ∈ bs, NoUnit c b) :
    NoUnit c bs.flatten := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hx
  exact h b hb x hxb

theorem splitAt_sep (c : Int) (a rest : List Int) (h : NoUnit c a) :
    splitAt c (a ++ c :: rest) = a :: splitAt c rest := by
  induction a with
  | nil => simp [splitAt]
  | cons x a ih =>
    have hx : x ≠ c := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    simp [splitAt, hx, ih']

theorem splitAt_last (c : Int) (a : List Int) (h : NoUnit c a) : splitAt c a = [a] := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have hx : x ≠ c := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    simp [splitAt, hx, ih']

theorem splitAt_join (c : Int) (a : List Int) (bs : List (List Int)) (ha : NoUnit c a)
    (hbs : ∀ b ∈ bs, NoUnit c b) :
    splitAt c (a ++ (bs.map (fun b => c :: b)).flatten) = a :: bs := by
  induction bs generalizing a with
  | nil => simp [splitAt_last c a ha]
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons, List.cons_append]
    rw [splitAt_sep c a _ ha, ih b (hbs b (by simp)) (fun b' hb' => hbs b' (by simp [hb']))]

theorem strip_append (p l : List Int) : strip p (p ++ l) = some l := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [strip, ih]

theorem stripAll_map (p : List Int) (ls : List (List Int)) :
    stripAll p (ls.map (fun l => p ++ l)) = some ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [stripAll, strip_append, ih]

theorem decode_hash (p s0 t : List Int) (als asms : List (List Int))
    (hp : NoUnit 10 p) (hs0 : NoUnit 10 s0) (hs0' : NoUnit 32 s0)
    (hals : ∀ a ∈ als, NoUnit 10 a ∧ NoUnit 32 a) (ht : NoUnit 10 t)
    (hasms : ∀ a ∈ asms, NoUnit 10 a) :
    decode (litPat ++ p ++ litPro ++ s0 ++ (als.map (fun a => litSp ++ a)).flatten ++ litRule ++ t ++
      (asms.map (fun a => litAs ++ a)).flatten) = some (p, s0 :: als, t, asms) := by
  have heq : litPat ++ p ++ litPro ++ s0 ++ (als.map (fun a => litSp ++ a)).flatten ++ litRule ++ t ++
      (asms.map (fun a => litAs ++ a)).flatten =
      (codes "pattern: " ++ p) ++ List.flatten (((codes "proves: " ++ (s0 ++ (als.map (fun a => 32 :: a)).flatten)) ::
        (codes "rule: " ++ t) :: asms.map (fun a => codes "assumes: " ++ a)).map (fun b => 10 :: b)) := by
    simp [litPat, litPro, litSp, litRule, litAs, List.map_map, Function.comp_def, List.append_assoc]
  have hA : NoUnit 10 (codes "pattern: " ++ p) := noUnit_append (by decide) hp
  have hB : ∀ b ∈ (codes "proves: " ++ (s0 ++ (als.map (fun a => 32 :: a)).flatten)) ::
      (codes "rule: " ++ t) :: asms.map (fun a => codes "assumes: " ++ a), NoUnit 10 b := by
    intro b hb
    simp only [List.mem_cons, List.mem_map] at hb
    rcases hb with rfl | rfl | ⟨a, ha, rfl⟩
    · refine noUnit_append (by decide) (noUnit_append hs0 (noUnit_flatten fun b hb => ?_))
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact noUnit_cons (by decide) (hals a ha).1
    · exact noUnit_append (by decide) ht
    · exact noUnit_append (by decide) (hasms a ha)
  rw [heq]
  unfold decode
  rw [splitAt_join 10 _ _ hA hB]
  simp only [List.head?_cons, List.tail_cons, Option.bind_some, Option.map_some, strip_append,
    stripAll_map]
  rw [splitAt_join 32 s0 als hs0' (fun a ha => (hals a ha).2)]

/-! ### `app`: appending a slice -/

def srcOf (γ : GlobalState) (which : Int) : List Int :=
  if which = 0 then γ.arrs "src" else γ.arrs "lit"

def AppPre (γ : GlobalState) (which a b w : Int) : Prop :=
  (which = 0 ∨ which = 1) ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ (srcOf γ which).length ∧ 0 ≤ w ∧
    w + (b - a) ≤ (γ.arrs "out").length

def AppPost (γ : GlobalState) (which a b w v : Int) (γ' : GlobalState) : Prop :=
  v = w + (b - a) ∧ γ'.vars = γ.vars ∧ γ'.arrs "src" = γ.arrs "src" ∧
    γ'.arrs "lit" = γ.arrs "lit" ∧ γ'.arrs "o" = γ.arrs "o" ∧
    (γ'.arrs "out").length = (γ.arrs "out").length ∧
    (γ'.arrs "out").take v.toNat = (γ.arrs "out").take w.toNat ++ slice (srcOf γ which) a b

def appSpec : Contract :=
  .returning
    (fun i => match i.2 with | [which, a, b, w] => AppPre i.1 which a b w | _ => False)
    (fun i v γ' => match i.2 with | [which, a, b, w] => AppPost i.1 which a b w v γ' | _ => False)

def specs : List (PName × Contract) := [("app", appSpec)]

def AP (γ : GlobalState) (which a b w0 : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "src" = γ.arrs "src" ∧ τ.arr "lit" = γ.arrs "lit" ∧
    τ.arr "o" = γ.arrs "o" ∧ (τ.arr "out").length = (γ.arrs "out").length ∧
    τ.lv "which" = which ∧ τ.lv "a" = a ∧ τ.lv "b" = b ∧
    a ≤ τ.lv "i" ∧ τ.lv "i" ≤ b ∧ τ.lv "w" = w0 + (τ.lv "i" - a) ∧
    (τ.arr "out").take (τ.lv "w").toNat = (γ.arrs "out").take w0.toNat ++ slice (srcOf γ which) a (τ.lv "i")

theorem app_step (out src X : List Int) (a i w c : Int)
    (hw : 0 ≤ w) (hwl : w.toNat < out.length) (ha : 0 ≤ a) (hai : a ≤ i) (hi : i.toNat < src.length)
    (htk : out.take w.toNat = X ++ slice src a i) (hc : c = src[i.toNat]?.getD 0) :
    (out.set w.toNat c).take (w + 1).toNat = X ++ slice src a (i + 1) := by
  rw [show (w + 1).toNat = w.toNat + 1 by omega, take_set_succ _ _ _ hwl, htk,
    slice_succ _ _ _ ha hai hi, hc, List.append_assoc]

set_option maxHeartbeats 2000000 in
theorem body_app : ProcWp (specContracts prog.table specs) appSpec prog.table "app" := by
  refine ⟨app, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [which, a, b, w], _ =>
    obtain ⟨hwh, ha0, hab, hbl, hw0, hwo⟩ := hpre
    dsimp only at hbl hwo
    simp only [app, appSpec]
    wp_steps
    wp_while AP γ which a b w
    case init =>
      wp_eval [AP]
      and_intros
      all_goals first | rfl | omega | (simp [slice_self]; done) | skip
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hv, hsg, hlg, hog, hol, hwv, hav, hbv, hai, hib, hwi, htk⟩ hg
      wp_eval at hg hwv hav hbv hai hib hwi htk hsg hlg hog hol hv
      have hi0 : 0 ≤ l "i" := by omega
      have hwl : (l "w").toNat < (g.arrs "out").length := by rw [hol]; omega
      have hw0' : 0 ≤ l "w" := by omega
      have hib' : (l "i").toNat < (srcOf γ which).length := by omega
      wp_if h
      · have hs : srcOf γ which = γ.arrs "src" := by unfold srcOf; rw [if_pos (by omega)]
        have hb : (l "i").toNat < (g.arrs "src").length := by rw [hsg, ← hs]; exact hib'
        wp_steps [hi0, hb, hw0', hwl]
        wp_eval [AP]
        and_intros
        all_goals first | rfl | omega | assumption | skip
        all_goals exact app_step _ _ _ _ _ _ _ hw0' hwl ha0 hai hib' htk (by rw [hsg, hs])
      · have hs : srcOf γ which = γ.arrs "lit" := by unfold srcOf; rw [if_neg (by omega)]
        have hb : (l "i").toNat < (g.arrs "lit").length := by rw [hlg, ← hs]; exact hib'
        wp_steps [hi0, hb, hw0', hwl]
        wp_eval [AP]
        and_intros
        all_goals first | rfl | omega | assumption | skip
        all_goals exact app_step _ _ _ _ _ _ _ hw0' hwl ha0 hai hib' htk (by rw [hlg, hs])
    case exit =>
      rintro ⟨g, l⟩ ⟨hv, hsg, hlg, hog, hol, hwv, hav, hbv, hai, hib, hwi, htk⟩ hg
      wp_eval at hg hwv hav hbv hai hib hwi htk hsg hlg hog hol hv
      wp_steps
      have hib2 : l "i" = b := by omega
      rw [hib2] at htk
      refine ⟨?_, hv, hsg, hlg, hog, hol, htk⟩
      dsimp only
      omega

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_app
  · cases hs

/-! ### `main`: one lemma per step

The globals `γ0` at entry, with `N` strings in `alsoProves` and `S` Assumes
lines (`Ctx`).  `Mid γ0 L γ w`: the globals `γ` agree with `γ0` except on `out`,
whose first `w` units are `L`.  `lit_step` and `str_step` append a literal and
an input string; `loop1` and `loop2` are the two loops; `main_wp` chains them. -/

def oo (γ : GlobalState) (k : Nat) : Int := (γ.arrs "o")[k]?.getD 0

/-- Input string `k` of the globals `γ`. -/
def gstr (γ : GlobalState) (k : Nat) : List Int := slice (γ.arrs "src") (oo γ k) (oo γ (k + 1))

def Mid (γ0 : GlobalState) (L : List Int) (γ : GlobalState) (w : Int) : Prop :=
  γ.vars = γ0.vars ∧ γ.arrs "src" = γ0.arrs "src" ∧ γ.arrs "lit" = γ0.arrs "lit" ∧
    γ.arrs "o" = γ0.arrs "o" ∧ (γ.arrs "out").length = (γ0.arrs "out").length ∧
    0 ≤ w ∧ (γ.arrs "out").take w.toNat = L

theorem mid_init (γ0 : GlobalState) : Mid γ0 [] γ0 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, Int.le_refl 0, by simp⟩

theorem mid_congr {γ0 γ : GlobalState} {L L' : List Int} {w : Int} (h : Mid γ0 L γ w) (e : L = L') :
    Mid γ0 L' γ w := e ▸ h

theorem len_LIT : LIT.length = 36 := by decide

theorem pre_lit {γ0 γ : GlobalState} {L : List Int} {a b w : Int}
    (hm : Mid γ0 L γ w) (hlit : γ0.arrs "lit" = LIT) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 36)
    (hw : w + (b - a) ≤ (γ0.arrs "out").length) : AppPre γ 1 a b w := by
  obtain ⟨_, _, hl, _, hol, hw0, _⟩ := hm
  have hsrc : srcOf γ 1 = LIT := by unfold srcOf; rw [if_neg (by decide), hl, hlit]
  refine ⟨Or.inr rfl, ha, hab, ?_, hw0, by rw [hol]; exact hw⟩
  rw [hsrc, len_LIT]; exact hb

theorem mid_lit {γ0 γ γ' : GlobalState} {L : List Int} {a b w v : Int}
    (hm : Mid γ0 L γ w) (hlit : γ0.arrs "lit" = LIT) (hab : a ≤ b) (hp : AppPost γ 1 a b w v γ') :
    Mid γ0 (L ++ slice LIT a b) γ' v ∧ v = w + (b - a) := by
  obtain ⟨hv, hs, hl, ho, hol, hw, ht⟩ := hm
  obtain ⟨hv', hvars, hs', hl', ho', hol', ht'⟩ := hp
  have hsrc : srcOf γ 1 = LIT := by unfold srcOf; rw [if_neg (by decide), hl, hlit]
  refine ⟨⟨hvars.trans hv, hs'.trans hs, hl'.trans hl, ho'.trans ho, hol'.trans hol, by omega, ?_⟩, hv'⟩
  rw [ht', ht, hsrc]

theorem mid_str {γ0 γ γ' : GlobalState} {L : List Int} {k : Nat} {w v : Int}
    (hm : Mid γ0 L γ w) (hab : oo γ0 k ≤ oo γ0 (k + 1))
    (hp : AppPost γ 0 (oo γ0 k) (oo γ0 (k + 1)) w v γ') :
    Mid γ0 (L ++ gstr γ0 k) γ' v ∧ v = w + (oo γ0 (k + 1) - oo γ0 k) := by
  obtain ⟨hv, hs, hl, ho, hol, hw, ht⟩ := hm
  obtain ⟨hv', hvars, hs', hl', ho', hol', ht'⟩ := hp
  have hsrc : srcOf γ 0 = γ0.arrs "src" := by unfold srcOf; rw [if_pos rfl, hs]
  refine ⟨⟨hvars.trans hv, hs'.trans hs, hl'.trans hl, ho'.trans ho, hol'.trans hol, by omega, ?_⟩, hv'⟩
  rw [ht', ht, hsrc]; rfl

/-- What `out` holds after the symbol. -/
def P1 (γ0 : GlobalState) : List Int := [] ++ slice LIT 0 9 ++ gstr γ0 0 ++ slice LIT 9 18 ++ gstr γ0 1

/-- `' ' + s` for the first `j` strings of `alsoProves`. -/
def AL (γ0 : GlobalState) (j : Nat) : List Int :=
  (((List.range j).map (fun i => gstr γ0 (i + 2))).map (fun a => litSp ++ a)).flatten

/-- What `out` holds after the text. -/
def P2 (γ0 : GlobalState) (N : Nat) : List Int :=
  P1 γ0 ++ AL γ0 N ++ slice LIT 19 26 ++ gstr γ0 (N + 2)

/-- `'\nassumes: ' + a` for the first `j` Assumes lines. -/
def AS (γ0 : GlobalState) (N j : Nat) : List Int :=
  (((List.range j).map (fun i => gstr γ0 (N + 3 + i))).map (fun a => litAs ++ a)).flatten

theorem AL_succ (γ0 : GlobalState) (j : Nat) :
    AL γ0 (j + 1) = AL γ0 j ++ (litSp ++ gstr γ0 (j + 2)) := by
  simp [AL, List.range_succ]

theorem AS_succ (γ0 : GlobalState) (N j : Nat) :
    AS γ0 N (j + 1) = AS γ0 N j ++ (litAs ++ gstr γ0 (N + 3 + j)) := by
  simp [AS, List.range_succ]

theorem final_eq (γ0 : GlobalState) (N S : Nat) :
    P2 γ0 N ++ AS γ0 N S =
      litPat ++ gstr γ0 0 ++ litPro ++ gstr γ0 1 ++
        (((List.range N).map (fun i => gstr γ0 (i + 2))).map (fun a => litSp ++ a)).flatten ++
        litRule ++ gstr γ0 (N + 2) ++
        (((List.range S).map (fun i => gstr γ0 (N + 3 + i))).map (fun a => litAs ++ a)).flatten := by
  simp only [P2, P1, AL, AS, List.nil_append, show slice LIT 0 9 = litPat by decide,
    show slice LIT 9 18 = litPro by decide, show slice LIT 19 26 = litRule by decide]

/-- The entry globals, with `N` strings in `alsoProves` and `S` Assumes lines. -/
structure Ctx (γ0 : GlobalState) (N S : Nat) : Prop where
  lit : γ0.arrs "lit" = LIT
  nal : γ0.vars "nal" = N
  nas : γ0.vars "nas" = S
  olen : (γ0.arrs "o").length = N + S + 4
  mono : ∀ j k : Nat, j ≤ k → k ≤ N + S + 3 →
    0 ≤ oo γ0 j ∧ oo γ0 j ≤ oo γ0 k ∧ oo γ0 k ≤ (γ0.arrs "src").length
  cap : 25 + (oo γ0 (N + S + 3) - oo γ0 0) + N + 10 * S ≤ (γ0.arrs "out").length

/-- What `main` leaves in `out[0..m)`. -/
def Final (γ0 : GlobalState) (N S : Nat) (e : Exit) : Prop :=
  (e.state.arr "out").take (e.state.gv "m").toNat = P2 γ0 N ++ AS γ0 N S

theorem hs_app : specOf specs "app" = some appSpec := rfl
theorem hp_app : prog.table "app" = some app := rfl

theorem eval_read {σ : State} {ga : GAVar} {e : Expr} {k : Nat} {arr : List Int}
    (he : evalExpr e σ = .ok (k : Int)) (hl : σ.glob.arrs ga = arr) (hk : k < arr.length) :
    evalExpr (.aread ga e) σ = .ok (arr[k]?.getD 0) := by
  subst hl
  simp [evalExpr, he, hk, Int.natCast_nonneg]

/-- `w := app(1, a, b, w)` appends `lit[a..b)`. -/
theorem lit_step {γ0 γ : GlobalState} {l : Var → Int} {L : List Int} {args : List Expr}
    {a b w : Int} {c : Cmd} {Q : Exit → Prop}
    (hargs : evalArgs args { glob := γ, loc := l } = .ok [1, a, b, w]) (hm : Mid γ0 L γ w)
    (hlit : γ0.arrs "lit" = LIT) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 36)
    (hw : w + (b - a) ≤ (γ0.arrs "out").length)
    (h : ∀ γ' v, Mid γ0 (L ++ slice LIT a b) γ' v → v = w + (b - a) →
      WpD prog.table (specContracts prog.table specs) c Q { glob := γ', loc := upd l "w" v }) :
    WpD prog.table (specContracts prog.table specs) ("w" ::= CALL "app" args ;; c) Q
      { glob := γ, loc := l } := by
  refine WpD.seq_wp (WpD.lcall_returning hs_app hargs hp_app rfl ?_ fun v γ' hp => ?_)
  · exact pre_lit hm hlit ha hab hb hw
  · obtain ⟨hm', hv⟩ := mid_lit hm hlit hab hp
    exact h γ' v hm' hv

/-- `a := o[k]; b := o[k + 1]; w := app(0, a, b, w)` appends input string `k`. -/
theorem str_step {γ0 γ : GlobalState} {l : Var → Int} {L : List Int} {ea eb : Expr}
    {k k' : Nat} {w : Int} {c : Cmd} {Q : Exit → Prop}
    (hkk : k' = k + 1) (hm : Mid γ0 L γ w) (hwv : l "w" = w)
    (hea : evalExpr ea { glob := γ, loc := l } = .ok (k : Int))
    (heb : evalExpr eb (({ glob := γ, loc := l } : State).updLocal "a" (oo γ0 k)) = .ok (k' : Int))
    (hk : k' < (γ0.arrs "o").length)
    (h0 : 0 ≤ oo γ0 k) (h1 : oo γ0 k ≤ oo γ0 k') (h2 : oo γ0 k' ≤ (γ0.arrs "src").length)
    (hw : w + (oo γ0 k' - oo γ0 k) ≤ (γ0.arrs "out").length)
    (h : ∀ γ' v, Mid γ0 (L ++ gstr γ0 k) γ' v → v = w + (oo γ0 k' - oo γ0 k) →
      WpD prog.table (specContracts prog.table specs) c Q
        { glob := γ', loc := upd (upd (upd l "a" (oo γ0 k)) "b" (oo γ0 k')) "w" v }) :
    WpD prog.table (specContracts prog.table specs)
      ("a" ::= A "o" ea ;; "b" ::= A "o" eb ;; "w" ::= CALL "app" [0, V "a", V "b", V "w"] ;; c)
      Q { glob := γ, loc := l } := by
  subst hkk
  have ho : γ.arrs "o" = γ0.arrs "o" := hm.2.2.2.1
  refine WpD.lassign_seq (v := oo γ0 k) (eval_read hea ho (by omega)) ?_
  refine WpD.lassign_seq (v := oo γ0 (k + 1)) (eval_read heb ho hk) ?_
  have hpre : AppPre γ 0 (oo γ0 k) (oo γ0 (k + 1)) w := by
    unfold AppPre srcOf
    rw [if_pos rfl, hm.2.1, hm.2.2.2.2.1]
    exact ⟨Or.inl rfl, h0, h1, h2, hm.2.2.2.2.2.1, hw⟩
  refine WpD.seq_wp (WpD.lcall_returning (vs := [0, oo γ0 k, oo γ0 (k + 1), w]) hs_app ?_
    hp_app rfl ?_ ?_)
  · wp_eval [hwv]
  · exact hpre
  · intro v γ' hp
    obtain ⟨hm', hv⟩ := mid_str hm h1 hp
    exact h γ' v hm' hv

/-- First loop: `j` strings of `alsoProves` written. -/
def I1 (γ0 : GlobalState) (N : Nat) (τ : State) : Prop :=
  ∃ j : Nat, τ.loc "j" = j ∧ j ≤ N ∧ Mid γ0 (P1 γ0 ++ AL γ0 j) τ.glob (τ.loc "w") ∧
    τ.loc "w" = 18 + (oo γ0 (j + 2) - oo γ0 0) + j

theorem loop1 {γ0 : GlobalState} {N S : Nat} (hc : Ctx γ0 N S) {c : Cmd} {Q : Exit → Prop}
    {σ : State} (h0 : I1 γ0 N σ)
    (hexit : ∀ γ' l', Mid γ0 (P1 γ0 ++ AL γ0 N) γ' (l' "w") →
      l' "w" = 18 + (oo γ0 (N + 2) - oo γ0 0) + N →
      WpD prog.table (specContracts prog.table specs) c Q { glob := γ', loc := l' }) :
    WpD prog.table (specContracts prog.table specs)
      (WHILE (V "j" <? G "nal")
        ("w" ::= CALL "app" [1, 18, 19, V "w"] ;;
          "a" ::= A "o" (V "j" + 2) ;; "b" ::= A "o" (V "j" + 3) ;;
          "w" ::= CALL "app" [0, V "a", V "b", V "w"] ;;
          "j" ::= V "j" + 1) ;; c) Q σ := by
  have hcap := hc.cap
  have hlo := hc.olen
  wp_while I1 γ0 N
  case init => exact h0
  case guard => intro τ _; wp_eval
  case body =>
    rintro ⟨γ', l'⟩ ⟨j, hj, hjN, hm, hw⟩ hg
    have hm' : Mid γ0 (P1 γ0 ++ AL γ0 j) γ' (l' "w") := hm
    have hv : γ'.vars "nal" = N := (congrFun hm'.1 _).trans hc.nal
    wp_eval at hj hw hg
    rw [hv] at hg
    have hjN' : j < N := by omega
    have m2 := hc.mono (j + 2) (j + 3) (by omega) (by omega)
    have m3 := hc.mono (j + 3) (N + S + 3) (by omega) (by omega)
    have m0 := hc.mono 0 (N + S + 3) (by omega) (by omega)
    refine lit_step (a := 18) (b := 19) (w := l' "w") (by first | rfl | wp_eval) hm' hc.lit
      (by decide) (by decide) (by decide) (by omega) fun γa va hma hva => ?_
    refine str_step (k := j + 2) (k' := j + 3) (w := va) rfl hma (by wp_eval)
      (by wp_eval [hj, Except.ok.injEq] <;> omega) (by wp_eval [hj, Except.ok.injEq] <;> omega)
      (by omega) m2.1 m2.2.1 m2.2.2 (by omega) fun γb vb hmb hvb => ?_
    wp_steps
    have e5 : oo γ0 (j + 1 + 2) = oo γ0 (j + 3) := congrArg (oo γ0) (by omega)
    refine ⟨j + 1, ?_, by omega, ?_, ?_⟩
    · (try wp_eval [hj]); omega
    · (try wp_eval)
      exact mid_congr hmb (by
        rw [AL_succ, show slice LIT 18 19 = litSp by decide]; simp only [List.append_assoc])
    · (try wp_eval); omega
  case exit =>
    rintro ⟨γ', l'⟩ ⟨j, hj, hjN, hm, hw⟩ hg
    have hm' : Mid γ0 (P1 γ0 ++ AL γ0 j) γ' (l' "w") := hm
    have hv : γ'.vars "nal" = N := (congrFun hm'.1 _).trans hc.nal
    wp_eval at hj hw hg
    rw [hv] at hg
    obtain rfl : j = N := by omega
    exact hexit γ' l' hm' hw

/-- Second loop: `j` Assumes lines written. -/
def I2 (γ0 : GlobalState) (N S : Nat) (τ : State) : Prop :=
  ∃ j : Nat, τ.loc "j" = j ∧ j ≤ S ∧ Mid γ0 (P2 γ0 N ++ AS γ0 N j) τ.glob (τ.loc "w") ∧
    τ.loc "w" = 25 + (oo γ0 (N + 3 + j) - oo γ0 0) + N + 10 * j

theorem loop2 {γ0 : GlobalState} {N S : Nat} (hc : Ctx γ0 N S) {c : Cmd} {Q : Exit → Prop}
    {σ : State} (h0 : I2 γ0 N S σ)
    (hexit : ∀ γ' l', Mid γ0 (P2 γ0 N ++ AS γ0 N S) γ' (l' "w") →
      WpD prog.table (specContracts prog.table specs) c Q { glob := γ', loc := l' }) :
    WpD prog.table (specContracts prog.table specs)
      (WHILE (V "j" <? G "nas")
        ("w" ::= CALL "app" [1, 26, 36, V "w"] ;;
          "a" ::= A "o" (G "nal" + 3 + V "j") ;; "b" ::= A "o" (G "nal" + 4 + V "j") ;;
          "w" ::= CALL "app" [0, V "a", V "b", V "w"] ;;
          "j" ::= V "j" + 1) ;; c) Q σ := by
  have hcap := hc.cap
  have hlo := hc.olen
  wp_while I2 γ0 N S
  case init => exact h0
  case guard => intro τ _; wp_eval
  case body =>
    rintro ⟨γ', l'⟩ ⟨j, hj, hjS, hm, hw⟩ hg
    have hm' : Mid γ0 (P2 γ0 N ++ AS γ0 N j) γ' (l' "w") := hm
    have hv : γ'.vars "nas" = S := (congrFun hm'.1 _).trans hc.nas
    wp_eval at hj hw hg
    rw [hv] at hg
    have hjS' : j < S := by omega
    have m := hc.mono (N + 3 + j) (N + 3 + j + 1) (by omega) (by omega)
    have m1 := hc.mono (N + 3 + j + 1) (N + S + 3) (by omega) (by omega)
    have m0 := hc.mono 0 (N + S + 3) (by omega) (by omega)
    refine lit_step (a := 26) (b := 36) (w := l' "w") (by first | rfl | wp_eval) hm' hc.lit
      (by decide) (by decide) (by decide) (by omega) fun γa va hma hva => ?_
    have hva' : γa.vars "nal" = N := (congrFun hma.1 _).trans hc.nal
    refine str_step (k := N + 3 + j) (k' := N + 3 + j + 1) (w := va) rfl hma (by wp_eval)
      (by wp_eval [hj, hva', Except.ok.injEq] <;> omega)
      (by wp_eval [hj, hva', Except.ok.injEq] <;> omega)
      (by omega) m.1 m.2.1 m.2.2 (by omega) fun γb vb hmb hvb => ?_
    wp_steps
    have e5 : oo γ0 (N + 3 + (j + 1)) = oo γ0 (N + 3 + j + 1) := congrArg (oo γ0) (by omega)
    refine ⟨j + 1, ?_, by omega, ?_, ?_⟩
    · (try wp_eval [hj]); omega
    · (try wp_eval)
      exact mid_congr hmb (by
        rw [AS_succ, show slice LIT 26 36 = litAs by decide]; simp only [List.append_assoc])
    · (try wp_eval); omega
  case exit =>
    rintro ⟨γ', l'⟩ ⟨j, hj, hjS, hm, hw⟩ hg
    have hm' : Mid γ0 (P2 γ0 N ++ AS γ0 N j) γ' (l' "w") := hm
    have hv : γ'.vars "nas" = S := (congrFun hm'.1 _).trans hc.nas
    wp_eval at hj hw hg
    rw [hv] at hg
    obtain rfl : j = S := by omega
    exact hexit γ' l' hm'

theorem main_wp {γ0 : GlobalState} {N S : Nat} (hc : Ctx γ0 N S) {l : Var → Int} :
    WpD prog.table (specContracts prog.table specs) main.body (Final γ0 N S)
      { glob := γ0, loc := l } := by
  have hcap := hc.cap
  have hlo := hc.olen
  have m0 := hc.mono 0 (N + S + 3) (by omega) (by omega)
  have m01 := hc.mono 0 1 (by omega) (by omega)
  have m1L := hc.mono 1 (N + S + 3) (by omega) (by omega)
  have m12 := hc.mono 1 2 (by omega) (by omega)
  have m2L := hc.mono 2 (N + S + 3) (by omega) (by omega)
  have mN := hc.mono (N + 2) (N + 3) (by omega) (by omega)
  have mNL := hc.mono (N + 3) (N + S + 3) (by omega) (by omega)
  simp only [main]
  -- "pattern: " and the pattern
  refine lit_step (a := 0) (b := 9) (w := 0) (by first | rfl | wp_eval) (mid_init γ0) hc.lit
    (by decide) (by decide) (by decide) (by omega) fun γ1 v1 hm1 hv1 => ?_
  refine str_step (k := 0) (k' := 1) (w := v1) rfl hm1 (by wp_eval) (by first | rfl | wp_eval)
    (by first | rfl | wp_eval) (by omega) m01.1 m01.2.1 m01.2.2 (by omega)
    fun γ2 v2 hm2 hv2 => ?_
  -- "\nproves: " and the symbol
  refine lit_step (a := 9) (b := 18) (w := v2) (by wp_eval) hm2 hc.lit
    (by decide) (by decide) (by decide) (by omega) fun γ3 v3 hm3 hv3 => ?_
  refine str_step (k := 1) (k' := 2) (w := v3) rfl hm3 (by wp_eval) (by first | rfl | wp_eval)
    (by first | rfl | wp_eval) (by omega) m12.1 m12.2.1 m12.2.2 (by omega)
    fun γ4 v4 hm4 hv4 => ?_
  -- alsoProves
  refine WpD.lassign_seq (v := 0) rfl ?_
  have e0 : oo γ0 (0 + 2) = oo γ0 2 := rfl
  refine loop1 hc ⟨0, ?_, Nat.zero_le _, ?_, ?_⟩ fun γ5 l5 hm5 hw5 => ?_
  · (try wp_eval); omega
  · (try wp_eval)
    exact mid_congr hm4 (by
      simp only [P1, AL, List.range_zero, List.map_nil, List.flatten_nil, List.append_nil])
  · (try wp_eval); omega
  -- "\nrule: " and the text
  refine lit_step (a := 19) (b := 26) (w := l5 "w") (by first | rfl | wp_eval) hm5 hc.lit
    (by decide) (by decide) (by decide) (by omega) fun γ6 v6 hm6 hv6 => ?_
  have hv6' : γ6.vars "nal" = N := (congrFun hm6.1 _).trans hc.nal
  refine str_step (k := N + 2) (k' := N + 3) (w := v6) rfl hm6 (by wp_eval)
    (by wp_eval [hv6', Except.ok.injEq] <;> omega) (by wp_eval [hv6', Except.ok.injEq] <;> omega)
    (by omega) mN.1 mN.2.1 mN.2.2 (by omega) fun γ7 v7 hm7 hv7 => ?_
  -- the Assumes lines
  refine WpD.lassign_seq (v := 0) rfl ?_
  have e0' : oo γ0 (N + 3 + 0) = oo γ0 (N + 3) := rfl
  refine loop2 hc ⟨0, ?_, Nat.zero_le _, ?_, ?_⟩ fun γ8 l8 hm8 => ?_
  · (try wp_eval); omega
  · (try wp_eval)
    exact mid_congr hm7 (by
      simp only [P2, AS, List.range_zero, List.map_nil, List.flatten_nil, List.append_nil])
  · (try wp_eval); omega
  -- m := w
  refine WpD.gassign (v := l8 "w") rfl ?_
  unfold Final
  wp_eval
  exact hm8.2.2.2.2.2.2

set_option hygiene false in
local notation "γ₀" => GlobalState.mk gv contents

theorem ruleHashInput_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hsrc := hlen "src"
  have ho := hlen "o"
  have hout := hlen "out"
  simp [prog, findSize, evalExpr, IntBinOp.apply] at hsrc ho hout
  simp only [spec, nal, nas, State.gv, State.arr] at hpre
  obtain ⟨hnsrc, hnal, hnas, hlitv, hmono, hcap, hp10, hsym, hasm⟩ := hpre
  have hoN : (gv "nal" + gv "nas" + 4).toNat = (gv "nal").toNat + (gv "nas").toNat + 4 := by
    rw [Int.toNat_add (Int.add_nonneg hnal hnas) (by decide), Int.toNat_add hnal hnas]; rfl
  have hc : Ctx γ₀ (gv "nal").toNat (gv "nas").toNat :=
    { lit := hlitv
      nal := (Int.toNat_of_nonneg hnal).symm
      nas := (Int.toNat_of_nonneg hnas).symm
      olen := ho.trans hoN
      mono := fun j k hjk hk => by
        obtain ⟨h1, h2, h3⟩ := hmono k (by rw [ho, hoN]; omega) j hjk
        refine ⟨h1, h2, ?_⟩
        show _ ≤ ((contents "src").length : Int)
        rw [hsrc, Int.toNat_of_nonneg hnsrc]; exact h3
      cap := by
        show _ ≤ ((contents "out").length : Int)
        rw [hout, Int.toNat_of_nonneg hnal, Int.toNat_of_nonneg hnas]
        exact Int.le_trans hcap (Int.self_le_toNat _) }
  refine WpD.conseq (main_wp hc) fun e he => ?_
  have he' : (e.state.arr "out").take (e.state.gv "m").toNat =
      P2 γ₀ (gv "nal").toNat ++ AS γ₀ (gv "nal").toNat (gv "nas").toNat := he
  show decode ((e.state.arr "out").take (e.state.gv "m").toNat) = _
  rw [he', final_eq]
  have hals : ∀ a ∈ alsoProves { glob := γ₀, loc := fun _ => 0 }, NoUnit 10 a ∧ NoUnit 32 a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi' := List.mem_range.mp hi
    exact hsym (i + 1) (by simp only [nal, State.gv] at hi'; omega)
  have hasms : ∀ a ∈ assumes { glob := γ₀, loc := fun _ => 0 }, NoUnit 10 a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi' := List.mem_range.mp hi
    have := hasm (i + 1) (by simp only [nas, State.gv] at hi'; omega)
    rwa [show (gv "nal").toNat + 2 + (i + 1) = (gv "nal").toNat + 3 + i by omega] at this
  exact decode_hash _ _ _ _ _ hp10 (hsym 0 (by omega)).1 (hsym 0 (by omega)).2 hals
    (hasm 0 (by omega)) hasms

end Leadline.RuleHashInput
