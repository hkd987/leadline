/-
Leadline dogfood run: `runName` and `parseRunName` in `packages/core/src/paths.ts`
(copied unchanged as `paths.ts`), against the rule "Parsing a run name gives back
its symbol folder and rule id" (pattern: round-trip).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.RunName

open LHL LHL.WP LHL.Interp

/-! ## Encoding

A string is a global array of its UTF-16 code units, with its length.

`runName(symbol, ruleId)` is `${symbolDir(symbol)}--${ruleId}`.  `symbolDir` is
encoded as in the run for its own rule: the loop reads the code unit `c = t[i]`;
a unit in `[A-Za-z0-9._-]` is copied and `i` moves by one; any other unit writes
`_` (95), and `i` moves by two when `c` is a high surrogate followed by a low one
(one code point under the `u` flag), by one otherwise.  It writes `sd` and returns
its length `s`.  The run name is built in `nm`: `sd[0..s)`, then `--` (45, 45),
then the rule id `r[0..nr)`; its length is `L = s + 2 + nr`.

`parseRunName(name)` takes `at = name.lastIndexOf('--')`: the loop tries `i` from
`L - 2` down to `0` and stops at the first `i` with `nm[i] = nm[i + 1] = 45`
(`at` stays `-1` when there is none).  When `at ≤ 0` or `at + 2 ≥ L` the result
is `undefined` (`ok = 0`); otherwise it is `ok = 1` with the symbol folder
`name.slice(0, at)`, the units `nm[0..at)`, and the rule id `name.slice(at + 2)`,
the units `nm[at + 2..L)`.  The slices are not copied: the encoding returns
their bounds.

The harness `main` makes the run name of the symbol `t` (length `n`) and the rule
id `r` (length `nr`), parses it, and stores `m = s`, `ok`, `pos = at` and
`len = L`. -/

/-- The class `[A-Za-z0-9._-]`: the units `symbolDir` keeps. -/
def allowed (e : Expr) : BExpr :=
  ((e >=? 65) &&? (e <=? 90)) ||? ((e >=? 97) &&? (e <=? 122)) ||?
  ((e >=? 48) &&? (e <=? 57)) ||? (e ==? 46) ||? (e ==? 95) ||? (e ==? 45)

def symbolDir : Proc where
  params := ["n"]
  locals := ["i", "j", "c", "d"]
  body :=
    "i" ::= 0 ;; "j" ::= 0 ;;
    WHILE (V "i" <? V "n")
      ("c" ::= A "t" (V "i") ;;
        IF (allowed (V "c"))
          (A "sd" (V "j") ::= V "c" ;; "i" ::= V "i" + 1)
          (A "sd" (V "j") ::= 95 ;; "d" ::= 0 ;;
            WHEN ((V "c" >=? 55296) &&? (V "c" <=? 56319) &&? (V "i" + 1 <? V "n"))
              ("d" ::= A "t" (V "i" + 1)) ;;
            IF ((V "d" >=? 56320) &&? (V "d" <=? 57343)) ("i" ::= V "i" + 2) ("i" ::= V "i" + 1)) ;;
        "j" ::= V "j" + 1) ;;
    RETURN (V "j")

def main : Proc where
  params := []
  locals := ["s", "k", "L", "at", "i", "a", "b"]
  body :=
    "s" ::= CALL "symbolDir" [G "n"] ;;
    "k" ::= 0 ;;
    WHILE (V "k" <? V "s") (A "nm" (V "k") ::= A "sd" (V "k") ;; "k" ::= V "k" + 1) ;;
    A "nm" (V "s") ::= 45 ;; A "nm" (V "s" + 1) ::= 45 ;;
    "k" ::= 0 ;;
    WHILE (V "k" <? G "nr") (A "nm" (V "s" + 2 + V "k") ::= A "r" (V "k") ;; "k" ::= V "k" + 1) ;;
    "L" ::= V "s" + 2 + G "nr" ;;
    "at" ::= -1 ;; "i" ::= V "L" - 2 ;;
    WHILE ((V "i" >=? 0) &&? (V "at" ==? -1))
      ("a" ::= A "nm" (V "i") ;; "b" ::= A "nm" (V "i" + 1) ;;
        IF ((V "a" ==? 45) &&? (V "b" ==? 45)) ("at" ::= V "i") ("i" ::= V "i" - 1)) ;;
    IF ((V "at" <=? 0) ||? (V "at" + 2 >=? V "L")) (G "ok" ::= 0) (G "ok" ::= 1) ;;
    G "m" ::= V "s" ;; G "pos" ::= V "at" ;; G "len" ::= V "L"

def prog : Program where
  ints := ["n", "nr", "m", "ok", "pos", "len"]
  arrays := [("t", G "n"), ("sd", G "n"), ("r", G "nr"), ("nm", G "n" + G "nr" + 2)]
  procs := [("main", main), ("symbolDir", symbolDir)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Parsing a run name gives back its symbol folder and rule id".
`Assumes: the symbol is not empty`; `Assumes: the rule id is lowercase ASCII
words joined by single hyphens`.

`pre`: `n ≥ 1` and every unit of the symbol is in `0..65535` (a non-empty
string); the rule id is `[a-z0-9]+(-[a-z0-9]+)*`.  `post`: the parse succeeds
(`ok = 1`); its symbol folder `nm[0..pos)` has the length `m` of `symbolDir`'s
result and the same units as `sd[0..m)`; its rule id `nm[pos + 2..len)` has the
length `nr` and the units of `r`. -/

/-- The class `[A-Za-z0-9._-]`, as a proposition. -/
def Allowed (c : Int) : Prop :=
  (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 46 ∨ c = 95 ∨ c = 45

/-- `r[0..nr)` matches `^[a-z0-9]+(-[a-z0-9]+)*$`: lowercase ASCII words joined by
single hyphens. -/
def RuleId (r : List Int) (nr : Int) : Prop :=
  1 ≤ nr ∧
    (∀ k : Nat, k < nr.toNat →
      (97 ≤ r.getD k 0 ∧ r.getD k 0 ≤ 122) ∨ (48 ≤ r.getD k 0 ∧ r.getD k 0 ≤ 57) ∨ r.getD k 0 = 45) ∧
    r.getD 0 0 ≠ 45 ∧ r.getD (nr.toNat - 1) 0 ≠ 45 ∧
    ∀ k : Nat, k + 1 < nr.toNat → ¬ (r.getD k 0 = 45 ∧ r.getD (k + 1) 0 = 45)

def spec : Spec where
  pre := fun σ => 1 ≤ σ.gv "n" ∧
    (∀ k : Nat, k < (σ.arr "t").length → 0 ≤ (σ.arr "t").getD k 0 ∧ (σ.arr "t").getD k 0 ≤ 65535) ∧
    RuleId (σ.arr "r") (σ.gv "nr")
  post := fun _ e =>
    e.state.gv "ok" = 1 ∧ e.state.gv "pos" = e.state.gv "m" ∧
      e.state.gv "len" = e.state.gv "pos" + 2 + e.state.gv "nr" ∧
      (∀ k : Nat, k < (e.state.gv "pos").toNat →
        (e.state.arr "nm").getD k 0 = (e.state.arr "sd").getD k 0) ∧
      ∀ k : Nat, k < (e.state.gv "nr").toNat →
        (e.state.arr "nm").getD ((e.state.gv "pos").toNat + 2 + k) 0 = (e.state.arr "r").getD k 0

/-! ## Checks against the tests

The rule's scenario: the run for "Fees.lateFee(int)" and
"late-fee-never-decreases" parses to "Fees.lateFee_int_" and
"late-fee-never-decreases".  Also: a folder name ending in `-` ("a-" and "x":
"a---x" splits at its last `--`).  Outside `pre`: the empty symbol ("--x" does
not parse) and a rule id with `--` ("a" and "x--y" parse to "a--x" and "y").
`post` accepts the scenario's result and rejects a parse that splits early. -/

def codes (s : String) : List Int := s.toList.map (fun c => (c.toNat : Int))

def input (ts rs : List Int) : State :=
  mkEntry prog (vals [("n", ts.length), ("nr", rs.length)]) (arrs [("t", ts), ("r", rs)])

/-- `(ok, folder, rule id)` after running `main` on `ts` and `rs`, or `none` on a fault. -/
def result (ts rs : List Int) : Option (Int × List Int × List Int) :=
  match runMain prog 2000 (input ts rs) [] with
  | .done (.ok e, _) =>
      let nm := e.state.arr "nm"
      let pos := (e.state.gv "pos").toNat
      some (e.state.gv "ok", nm.take pos, (nm.drop (pos + 2)).take ((e.state.gv "len").toNat - pos - 2))
  | _ => none

example : result (codes "Fees.lateFee(int)") (codes "late-fee-never-decreases") =
    some (1, codes "Fees.lateFee_int_", codes "late-fee-never-decreases") := by decide
example : result (codes "a-") (codes "x") = some (1, codes "a-", codes "x") := by decide
example : (result [] (codes "x")).map (·.1) = some 0 := by decide
example : result (codes "a") (codes "x--y") = some (1, codes "a--x", codes "y") := by decide

def final (ts rs sd nm : List Int) (ok pos : Int) : State :=
  (((((input ts rs).updGVar "m" sd.length).updGVar "ok" ok).updGVar "pos" pos).updGVar "len"
    nm.length).updArr "sd" sd |>.updArr "nm" nm

example : spec.post (input [] []) (.ok (final (codes "a-") (codes "x") (codes "a-")
    (codes "a---x") 1 2)) := by
  simp only [spec]; decide
example : ¬ spec.post (input [] []) (.ok (final (codes "a-") (codes "x") (codes "a-")
    (codes "a---x") 1 1)) := by
  simp only [spec]; decide

/-! ## Proof

The contract of `symbolDir` (as in the run for its own rule, with
the frame of this program): it changes
only `sd`, returns `0 ≤ v ≤ n` (at least one unit for a non-empty symbol), every
unit of `sd[0..v)` is in the class, and either `sd[0..v)` is `t[0..n)` unchanged
or it holds an underscore. -/

/-- Every unit of `xs[0..m)` is in the class. -/
@[irreducible] def Ok (xs : List Int) (m : Nat) : Prop :=
  ∀ k, k < m → Allowed (xs[k]?.getD 0)

/-- `xs[0..j)` is `t[0..j)` and `i = j`, or `xs[0..j)` holds an underscore. -/
@[irreducible] def Same (xs t : List Int) (i j : Int) : Prop :=
  (i = j ∧ ∀ k : Nat, k < j.toNat → xs[k]?.getD 0 = t[k]?.getD 0) ∨
    ∃ k : Nat, k < j.toNat ∧ xs[k]?.getD 0 = 95

def symbolDirSpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ (i.1.arrs "t").length ∧
      i.2.headD 0 ≤ (i.1.arrs "sd").length)
    fun i v γ' => γ'.vars = i.1.vars ∧ γ'.arrs "t" = i.1.arrs "t" ∧ γ'.arrs "r" = i.1.arrs "r" ∧
      γ'.arrs "nm" = i.1.arrs "nm" ∧
      (γ'.arrs "sd").length = (i.1.arrs "sd").length ∧
      0 ≤ v ∧ v ≤ i.2.headD 0 ∧ (0 < i.2.headD 0 → 0 < v) ∧ Ok (γ'.arrs "sd") v.toNat ∧
      Same (γ'.arrs "sd") (i.1.arrs "t") (i.2.headD 0) v

def specs : List (PName × Contract) := [("symbolDir", symbolDirSpec)]

theorem gs (l : List Int) (i k : Nat) (v : Int) (hi : i < l.length) :
    (l.set i v)[k]?.getD 0 = if i = k then v else l[k]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : i = k
  · subst h; simp [hi]
  · simp [h]

theorem ok_push (xs : List Int) (j : Int) (m : Nat) (v : Int) (hj : j.toNat < xs.length)
    (h : Ok xs j.toNat) (hv : Allowed v) (hm : m = j.toNat + 1) : Ok (xs.set j.toNat v) m := by
  subst hm
  unfold Ok at h ⊢
  intro k hk
  rw [gs _ _ _ _ hj]
  by_cases e : j.toNat = k
  · rw [if_pos e]; exact hv
  · rw [if_neg e]; exact h k (by omega)

theorem same_copy (xs t : List Int) (i j i' j' v : Int) (hj0 : 0 ≤ j) (hj : j.toNat < xs.length)
    (h : Same xs t i j) (hv : v = t[i.toNat]?.getD 0) (hi : i' = i + 1) (hj' : j' = j + 1) :
    Same (xs.set j.toNat v) t i' j' := by
  subst hi hj' hv
  unfold Same at h ⊢
  rcases h with ⟨hij, hc⟩ | ⟨k, hk, h95⟩
  · left
    refine ⟨by omega, fun k hk => ?_⟩
    rw [gs _ _ _ _ hj]
    by_cases e : j.toNat = k
    · rw [if_pos e, ← e, hij]
    · rw [if_neg e]; exact hc k (by omega)
  · right
    refine ⟨k, by omega, ?_⟩
    rw [gs _ _ _ _ hj, if_neg (by omega)]; exact h95

theorem same_95 (xs t : List Int) (i' j j' : Int) (hj0 : 0 ≤ j) (hj : j.toNat < xs.length)
    (hj' : j' = j + 1) : Same (xs.set j.toNat 95) t i' j' := by
  subst hj'
  unfold Same
  right
  refine ⟨j.toNat, by omega, ?_⟩
  rw [gs _ _ _ _ hj, if_pos rfl]

/-- Loop invariant: `i` units read, `j` written, all in the class. -/
def inv (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "t" = γ.arrs "t" ∧ τ.arr "r" = γ.arrs "r" ∧ τ.arr "nm" = γ.arrs "nm" ∧
    (τ.arr "sd").length = (γ.arrs "sd").length ∧ τ.lv "n" = n ∧ 0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ τ.lv "i" ∧ τ.lv "i" ≤ n ∧
    (0 < τ.lv "i" → 0 < τ.lv "j") ∧ Ok (τ.arr "sd") (τ.lv "j").toNat ∧
    Same (τ.arr "sd") (γ.arrs "t") (τ.lv "i") (τ.lv "j")

set_option maxHeartbeats 4000000 in
theorem body_symbolDir :
    ProcWp (specContracts prog.table specs) symbolDirSpec prog.table "symbolDir" := by
  refine ⟨symbolDir, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [n], _ =>
    obtain ⟨hn, hnt, hnsd⟩ := hpre
    simp only [List.headD_cons] at hn hnt hnsd
    simp only [symbolDir, symbolDirSpec]
    wp_steps
    wp_while inv γ n
    case init =>
      wp_eval [inv]
      and_intros
      all_goals first | rfl | omega | skip
      · unfold Ok; intro k hk; omega
      · unfold Same; left; exact ⟨rfl, fun k hk => by omega⟩
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hv, ht, hr, hp, hsd, hnv, hj0, hji, hin, hpos, hok, hsame⟩ hg
      wp_eval at hg hnv hj0 hji hin hpos hok hsame ht hr hp hsd hv
      have hi0 : 0 ≤ l "i" := by omega
      have hb : (l "i").toNat < (g.arrs "t").length := by rw [ht]; omega
      have hjlt : (l "j").toNat < (g.arrs "sd").length := by rw [hsd]; omega
      wp_step [hi0, hb]
      simp only [allowed]
      wp_if h
      · wp_steps [hj0, hjlt]
        wp_eval [inv]
        and_intros
        all_goals first | rfl | omega | assumption | skip
        · exact ok_push _ _ _ _ hjlt hok (by unfold Allowed; omega) (by omega)
        · exact same_copy _ _ _ _ _ _ _ hj0 hjlt hsame (by rw [ht]) (by omega) (by omega)
      · wp_step [hj0, hjlt]
        wp_step [hj0, hjlt]
        wp_step
        wp_step
        wp_if h2
        · have hi1 : 0 ≤ l "i" + 1 := by omega
          have hb2 : (l "i" + 1).toNat < (g.arrs "t").length := by rw [ht]; omega
          wp_step [hi1, hb2]
          wp_if h3
          all_goals
            wp_steps
            wp_eval [inv]
            and_intros
            all_goals first | rfl | omega | assumption | skip
            · exact ok_push _ _ _ _ hjlt hok (by unfold Allowed; omega) (by omega)
            · exact same_95 _ _ _ _ _ hj0 hjlt (by omega)
        · wp_steps
          wp_eval [inv]
          and_intros
          all_goals first | rfl | omega | assumption | skip
          · exact ok_push _ _ _ _ hjlt hok (by unfold Allowed; omega) (by omega)
          · exact same_95 _ _ _ _ _ hj0 hjlt (by omega)
    case exit =>
      rintro ⟨g, l⟩ ⟨hv, ht, hr, hp, hsd, hnv, hj0, hji, hin, hpos, hok, hsame⟩ hg
      wp_eval at hg hnv hj0 hji hin hpos hok hsame ht hr hp hsd hv
      have hin' : l "i" = n := by omega
      rw [hin'] at hsame hpos
      wp_steps
      wp_eval
      and_intros
      all_goals first | rfl | omega | assumption | skip

/-! ### The run name and its parse -/

/-- `xs[off + q] = src[q]` below `k`. -/
def Copied (xs src : List Int) (off k : Nat) : Prop :=
  ∀ q, q < k → xs[off + q]?.getD 0 = src[q]?.getD 0

theorem copied_push (xs src : List Int) (off k m i : Nat) (v : Int) (hi : i = off + k)
    (hk : i < xs.length) (h : Copied xs src off k) (hv : v = src[k]?.getD 0) (hm : m = k + 1) :
    Copied (xs.set i v) src off m := by
  subst hi hm hv
  intro q hq
  rw [gs _ _ _ _ hk]
  by_cases e : off + k = q + off ∨ k = q
  · have : k = q := by omega
    subst this; rw [if_pos rfl]
  · rw [if_neg (by omega)]; exact h q (by omega)

theorem copied_keep (xs src : List Int) (off k i : Nat) (v : Int) (h : Copied xs src off k)
    (hi : off + k ≤ i) (hil : i < xs.length) : Copied (xs.set i v) src off k := by
  intro q hq
  rw [gs _ _ _ _ hil, if_neg (by omega)]; exact h q hq

/-- A `--` at `i ≥ s` in `sd ++ "--" ++ r` is the one at `s`: the rule id neither starts
with `-` nor holds `--`. -/
theorem only_at (nm r : List Int) (s nr i : Nat) (hc : Copied nm r (s + 2) nr) (hnr : 1 ≤ nr)
    (hr0 : ¬ r[0]?.getD 0 = 45)
    (hdd : ∀ k : Nat, k + 1 < nr → ¬ (r[k]?.getD 0 = 45 ∧ r[k + 1]?.getD 0 = 45))
    (hi : s ≤ i) (hi2 : i ≤ s + nr) (ha : nm[i]?.getD 0 = 45) (hb : nm[i + 1]?.getD 0 = 45) :
    i = s := by
  by_cases e : i = s
  · exact e
  · exfalso
    by_cases e1 : i = s + 1
    · subst e1
      have h0 := hc 0 (by omega)
      rw [show s + 2 + 0 = s + 1 + 1 by omega] at h0
      rw [h0] at hb
      exact hr0 hb
    · have h1 := hc (i - s - 2) (by omega)
      have h2 := hc (i - s - 2 + 1) (by omega)
      rw [show s + 2 + (i - s - 2) = i by omega] at h1
      rw [show s + 2 + (i - s - 2 + 1) = i + 1 by omega] at h2
      exact hdd (i - s - 2) (by omega) ⟨by rw [← h1]; exact ha, by rw [← h2]; exact hb⟩

/-- The spec's `post`, on the final arrays and values. -/
def RnPost (nm sd r : List Int) (ok pos len m nr : Int) : Prop :=
  ok = 1 ∧ pos = m ∧ len = pos + 2 + nr ∧
    (∀ k : Nat, k < pos.toNat → nm.getD k 0 = sd.getD k 0) ∧
    ∀ k : Nat, k < nr.toNat → nm.getD (pos.toNat + 2 + k) 0 = r.getD k 0

theorem spec_post (σ : State) (e : Exit) :
    spec.post σ e = RnPost (e.state.arr "nm") (e.state.arr "sd") (e.state.arr "r")
      (e.state.gv "ok") (e.state.gv "pos") (e.state.gv "len") (e.state.gv "m") (e.state.gv "nr") :=
  rfl

theorem rnpost_of (nm sd r : List Int) (ok pos len m nr s nr0 : Int) (hok : ok = 1)
    (hpos : pos = s) (hm : m = s) (hnr : nr = nr0) (hlen : len = s + 2 + nr)
    (hc1 : Copied nm sd 0 s.toNat) (hc2 : Copied nm r (s.toNat + 2) nr0.toNat) :
    RnPost nm sd r ok pos len m nr := by
  unfold RnPost
  rw [hok, hpos, hm, hlen, hnr]
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun k hk => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    have h := hc1 k hk
    rw [Nat.zero_add] at h
    exact h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    exact hc2 k hk

/-- The first copy: `sd[0..k)` to `nm[0..k)`. -/
def LA (γ : GlobalState) (s : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "sd" = γ.arrs "sd" ∧ τ.arr "r" = γ.arrs "r" ∧
    (τ.arr "nm").length = (γ.arrs "nm").length ∧ τ.lv "s" = s ∧ 0 ≤ τ.lv "k" ∧ τ.lv "k" ≤ s ∧
    Copied (τ.arr "nm") (γ.arrs "sd") 0 (τ.lv "k").toNat

/-- The second copy: `r[0..k)` to `nm[s+2..s+2+k)`, after the `--`. -/
def LB (γ : GlobalState) (s nr : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ γ.vars "nr" = nr ∧ τ.arr "sd" = γ.arrs "sd" ∧ τ.arr "r" = γ.arrs "r" ∧
    (τ.arr "nm").length = (γ.arrs "nm").length ∧ τ.lv "s" = s ∧ 0 ≤ τ.lv "k" ∧ τ.lv "k" ≤ nr ∧
    Copied (τ.arr "nm") (γ.arrs "sd") 0 s.toNat ∧
    (τ.arr "nm")[s.toNat]?.getD 0 = 45 ∧ (τ.arr "nm")[s.toNat + 1]?.getD 0 = 45 ∧
    Copied (τ.arr "nm") (γ.arrs "r") (s.toNat + 2) (τ.lv "k").toNat

/-- The search for the last `--`, from `L - 2` down: it finds the one at `s`. -/
def LC (g : GlobalState) (s nr : Int) (τ : State) : Prop :=
  τ.glob = g ∧ τ.lv "s" = s ∧ τ.lv "L" = s + 2 + nr ∧ s ≤ τ.lv "i" ∧ τ.lv "i" ≤ s + nr ∧
    (τ.lv "at" = -1 ∨ (τ.lv "at" = s ∧ τ.lv "i" = s))

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_symbolDir
  · cases hs

/-! ## The theorem -/

set_option maxHeartbeats 4000000 in
theorem runName_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have ht := hlen "t"
  have hsd := hlen "sd"
  have hr := hlen "r"
  have hnm := hlen "nm"
  simp [prog, findSize, evalExpr, IntBinOp.apply] at ht hsd hr hnm
  simp only [spec] at hpre
  obtain ⟨hn, -, hrid⟩ := hpre
  unfold RuleId at hrid
  wp_eval at hn hrid
  obtain ⟨hnr1, -, hr0, -, hrdd⟩ := hrid
  have hti : ((contents ⟨"t"⟩).length : Int) = gv ⟨"n"⟩ := by
    rw [ht]; exact Int.toNat_of_nonneg (by omega)
  have hsdi : ((contents ⟨"sd"⟩).length : Int) = gv ⟨"n"⟩ := by
    rw [hsd]; exact Int.toNat_of_nonneg (by omega)
  have hri : ((contents ⟨"r"⟩).length : Int) = gv ⟨"nr"⟩ := by
    rw [hr]; exact Int.toNat_of_nonneg (by omega)
  have hnmi : ((contents ⟨"nm"⟩).length : Int) = gv ⟨"n"⟩ + gv ⟨"nr"⟩ + 2 := by
    rw [hnm]; exact Int.toNat_of_nonneg (by omega)
  simp only [main]
  wp_call
  case pre => wp_eval; omega
  case post =>
    intro s γ₁ ⟨hvars, ht1, hr1, hnm1, hsd1, hs0, hsn, hpos, _hok, _hsame⟩
    try wp_eval at hvars ht1 hr1 hnm1 hsd1 hsn hpos
    try simp only [List.headD_cons] at hsn hpos
    have hs1 : 1 ≤ s := hpos (by omega)
    have hnrv : γ₁.vars "nr" = gv ⟨"nr"⟩ := by rw [hvars]
    wp_steps
    wp_while LA γ₁ s
    case init =>
      wp_eval [LA]
      and_intros
      all_goals first | rfl | omega | assumption | skip
      · intro q hq; omega
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hv, hsd', hr', hnml, hsv, hk0, hks, hcp⟩ hg
      wp_eval at hg hv hsd' hr' hnml hsv hk0 hks hcp
      have hb : (l "k").toNat < (g.arrs "sd").length := by rw [hsd', hsd1]; omega
      have hw : (l "k").toNat < (g.arrs "nm").length := by rw [hnml, hnm1]; omega
      wp_steps [hk0, hb, hw]
      wp_eval [LA]
      and_intros
      all_goals first | rfl | omega | assumption | skip
      · exact copied_push _ _ _ _ _ _ _ (by omega) hw hcp (by rw [hsd']) (by omega)
    case exit =>
      rintro ⟨g, l⟩ ⟨hv, hsd', hr', hnml, hsv, hk0, hks, hcp⟩ hg
      wp_eval at hg hv hsd' hr' hnml hsv hk0 hks hcp
      have hks' : (l "k").toNat = s.toNat := by omega
      rw [hks'] at hcp
      have h0 : 0 ≤ l "s" := by omega
      have h1 : (l "s").toNat < (g.arrs "nm").length := by rw [hnml, hnm1]; omega
      have h0' : 0 ≤ l "s" + 1 := by omega
      have h1' : (l "s" + 1).toNat < (g.arrs "nm").length := by rw [hnml, hnm1]; omega
      have h2 : (l "s" + 1).toNat < ((g.arrs "nm").set (l "s").toNat 45).length := by
        simp only [List.length_set]; exact h1'
      wp_step [h0, h1]
      wp_step [h0', h1', h2, List.length_set]
      wp_steps
      wp_while LB γ₁ s (gv ⟨"nr"⟩)
      case init =>
        wp_eval [LB]
        and_intros
        all_goals first | rfl | omega | assumption | skip
        all_goals first
          | exact copied_keep _ _ _ _ _ _ (copied_keep _ _ _ _ _ _ hcp (by omega) h1) (by omega) h2
          | (rw [gs _ _ _ _ h2, if_neg (by omega), gs _ _ _ _ h1, if_pos (by omega)])
          | (rw [gs _ _ _ _ h2, if_pos (by omega)])
          | (intro q hq; omega)
          | ((repeat' split) <;> first | rfl | omega)
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨g, l⟩ ⟨hv, hnrg, hsd', hr', hnml, hsv, hk0, hknr, hcp1, h45a, h45b, hcp2⟩ hg
        wp_eval at hg hv hnrg hsd' hr' hnml hsv hk0 hknr hcp1 h45a h45b hcp2
        have hgnr : g.vars "nr" = gv ⟨"nr"⟩ := by rw [hv]; exact hnrg
        have hb : (l "k").toNat < (g.arrs "r").length := by rw [hr', hr1]; omega
        have hw0 : 0 ≤ l "s" + 2 + l "k" := by omega
        have hw : (l "s" + 2 + l "k").toNat < (g.arrs "nm").length := by rw [hnml, hnm1]; omega
        wp_steps [hk0, hb, hw0, hw]
        wp_eval [LB]
        and_intros
        all_goals first | rfl | omega | assumption | skip
        all_goals first
          | exact copied_keep _ _ _ _ _ _ hcp1 (by omega) hw
          | (rw [gs _ _ _ _ hw, if_neg (by omega)]; exact h45a)
          | (rw [gs _ _ _ _ hw, if_neg (by omega)]; exact h45b)
          | exact copied_push _ _ _ _ _ _ _ (by omega) hw hcp2 (by rw [hr']) (by omega)
      case exit =>
        rintro ⟨g, l⟩ ⟨hv, hnrg, hsd', hr', hnml, hsv, hk0, hknr, hcp1, h45a, h45b, hcp2⟩ hg
        wp_eval at hg hv hnrg hsd' hr' hnml hsv hk0 hknr hcp1 h45a h45b hcp2
        have hgnr : g.vars "nr" = gv ⟨"nr"⟩ := by rw [hv]; exact hnrg
        have hkn : (l "k").toNat = (gv ⟨"nr"⟩).toNat := by omega
        rw [hkn, hr1] at hcp2
        wp_steps
        wp_while LC g s (gv ⟨"nr"⟩)
        case init =>
          wp_eval [LC]
          omega
        case guard => intro τ _; wp_eval
        case body =>
          rintro ⟨g', l'⟩ ⟨hgg, hs', hL, hsi, hin, hat⟩ hgc
          obtain rfl : g' = g := hgg
          wp_eval at hgc hs' hL hsi hin hat
          have hi0 : 0 ≤ l' "i" := by omega
          have hb1 : (l' "i").toNat < (g'.arrs "nm").length := by rw [hnml, hnm1]; omega
          have hi1 : 0 ≤ l' "i" + 1 := by omega
          have hb2 : (l' "i" + 1).toNat < (g'.arrs "nm").length := by rw [hnml, hnm1]; omega
          wp_step [hi0, hb1]
          wp_step [hi1, hb2]
          wp_if h
          · have hb' : (g'.arrs "nm")[(l' "i").toNat + 1]?.getD 0 = 45 := by
              rw [show (l' "i").toNat + 1 = (l' "i" + 1).toNat by omega]; exact h.2
            have e := only_at _ _ s.toNat (gv ⟨"nr"⟩).toNat (l' "i").toNat hcp2 (by omega) hr0 hrdd
              (by omega) (by omega) h.1 hb'
            wp_steps
            wp_eval [LC]
            omega
          · have hne : l' "i" ≠ s := by
              intro e
              have ha : (g'.arrs "nm")[(l' "i").toNat]?.getD 0 = 45 := by
                rw [show (l' "i").toNat = s.toNat by omega]; exact h45a
              have hb : (g'.arrs "nm")[(l' "i" + 1).toNat]?.getD 0 = 45 := by
                rw [show (l' "i" + 1).toNat = s.toNat + 1 by omega]; exact h45b
              omega
            wp_steps
            wp_eval [LC]
            omega
        case exit =>
          rintro ⟨g', l'⟩ ⟨hgg, hs', hL, hsi, hin, hat⟩ hgc
          obtain rfl : g' = g := hgg
          wp_eval at hgc hs' hL hsi hin hat
          have hats : l' "at" = s := by omega
          wp_if hif
          · exfalso; omega
          · wp_steps
            rw [spec_post]
            wp_eval
            rw [hsd', hr', hr1]
            exact rnpost_of _ _ _ _ _ _ _ _ s (gv ⟨"nr"⟩) rfl (by omega) (by omega) hgnr
              (by omega) hcp1 hcp2

end Leadline.RunName
