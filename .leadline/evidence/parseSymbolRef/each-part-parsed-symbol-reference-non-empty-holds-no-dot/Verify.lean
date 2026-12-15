/-
Leadline run: `parseSymbolRef` in `packages/core/src/symbols.ts` (copied unchanged
as `symbols.ts`), against the rule "Each part of a parsed symbol reference is
non-empty and holds no dot or parenthesis" (pattern: bounds).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.ParseSymbolRef

open LHL LHL.WP LHL.Interp

/-! ## Encoding

`text` (`Assumes: the reference is any string`) is the global array `t` of its
`n` UTF-16 code units.  `(` is 40, `)` is 41 and `.` is 46; none of them is
half of a surrogate pair, so a code unit equal to one of them is that code
point, and the `u` regexes' `[^()]` is "a code unit other than 40 and 41".

`/^([^()]+?)(?:\(([^()]*)\))?$/u` matches exactly when the text is a head
without parentheses, at least one code unit long, then nothing, or `(`, a
signature without parentheses, and `)` at the very end.  `main` finds `p`, the
first parenthesis (or `n`), and sets the global `m` to 1 exactly when that
holds: `p = n > 0`, or `p > 0`, `t[p]` is `(`, `t[n-1]` is `)` and no
parenthesis lies strictly between.  The head, `match[1]`, is then `t[0..p)`:
the lazy `+?` cannot stop before `p`, since a code unit after a shorter head is
neither `(` nor the end.

`parts` is the rest of the function when the regex matched.  `head.split('.')`
is `np` parts, part `k` being `t[ps[k]..pe[k])`, cut at every `.` of the head.
`path.some(p => !/^[\p{L}_$][\p{L}\p{N}_$]*$/u.test(p))` tests the parts in
order and stops at the first that fails: an empty part fails (the regex needs
a code point), and a non-empty part passes or fails as `HAVOC "h"` says, which
over-approximates the Unicode classes `\p{L}` and `\p{N}`.  `res` is 1 for
`ok`, 0 for `err`.  The signature, `match[2]`, and the error messages are not
encoded: the rule reads only the parts of a parsed reference. -/

def parts : Cmd :=
  G "np" ::= 0 ;; "s" ::= 0 ;; "i" ::= 0 ;;
  WHILE (V "i" <? V "p")
    ("c" ::= A "t" (V "i") ;;
      WHEN (V "c" ==? 46)
        (A "ps" (G "np") ::= V "s" ;; A "pe" (G "np") ::= V "i" ;; G "np" ::= G "np" + 1 ;;
          "s" ::= V "i" + 1) ;;
      "i" ::= V "i" + 1) ;;
  A "ps" (G "np") ::= V "s" ;; A "pe" (G "np") ::= V "p" ;; G "np" ::= G "np" + 1 ;;
  "k" ::= 0 ;; "bad" ::= 0 ;;
  WHILE (V "k" <? G "np" &&? V "bad" ==? 0)
    ("a" ::= A "ps" (V "k") ;; "b" ::= A "pe" (V "k") ;;
      IF (V "a" ==? V "b") ("bad" ::= 1) (HAVOC "h" ;; WHEN (V "h" ==? 0) ("bad" ::= 1)) ;;
      "k" ::= V "k" + 1) ;;
  IF (V "bad" ==? 0) (G "res" ::= 1) (G "res" ::= 0)

def main : Proc where
  params := []
  locals := ["p", "go", "c", "d", "q", "s", "i", "k", "bad", "a", "b", "h"]
  body :=
    "p" ::= 0 ;; "go" ::= 1 ;;
    WHILE (V "p" <? G "n" &&? V "go" ==? 1)
      ("c" ::= A "t" (V "p") ;;
        IF (V "c" ==? 40 ||? V "c" ==? 41) ("go" ::= 0) ("p" ::= V "p" + 1)) ;;
    G "m" ::= 0 ;;
    IF (V "p" ==? G "n") (WHEN (G "n" >? 0) (G "m" ::= 1))
      (WHEN (V "p" >? 0)
        ("c" ::= A "t" (V "p") ;; "d" ::= A "t" (G "n" - 1) ;;
          WHEN (V "c" ==? 40 &&? V "d" ==? 41)
            ("q" ::= V "p" + 1 ;; "go" ::= 1 ;;
              WHILE (V "q" <? G "n" - 1 &&? V "go" ==? 1)
                ("c" ::= A "t" (V "q") ;;
                  IF (V "c" ==? 40 ||? V "c" ==? 41) ("go" ::= 0) ("q" ::= V "q" + 1)) ;;
              WHEN (V "go" ==? 1) (G "m" ::= 1)))) ;;
    IF (G "m" ==? 1) parts (G "res" ::= 0)

def prog : Program where
  ints := ["n", "m", "np", "res"]
  arrays := [("t", G "n"), ("ps", G "n" + 1), ("pe", G "n" + 1)]
  procs := [("main", main)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Each part of a parsed symbol reference is non-empty and holds no dot or
parenthesis".  `Assumes: the reference is any string`.  The parts are the
elements of `path`, which the rule's scenario calls the parts, apart from the
signature.

`pre`: `n` is at least 0 and every code unit is in `0..65535`.  `post`: when
the function returns `ok` (`res = 1`) there is at least one part, every part is
non-empty, lies in the text and holds no `.`, `(` or `)`; and the parts are the
text up to its end or its first `(`, cut at each `.`: the first starts at 0,
each next one starts just after a `.` that ends the one before, and the last
ends at the end of the text or at a `(`. -/

/-- No `.`, `(` or `)` in `t[a..b)`. -/
def Clean (σ : State) (a b : Int) : Prop :=
  ∀ i : Nat, i < b.toNat → a ≤ i →
    (σ.arr "t").getD i 0 ≠ 46 ∧ (σ.arr "t").getD i 0 ≠ 40 ∧ (σ.arr "t").getD i 0 ≠ 41

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧
    ∀ i : Nat, i < (σ.gv "n").toNat → 0 ≤ (σ.arr "t").getD i 0 ∧ (σ.arr "t").getD i 0 < 65536
  post := fun σ e => e.state.gv "res" = 1 →
    1 ≤ e.state.gv "np" ∧
    (∀ k : Nat, k < (e.state.gv "np").toNat →
      0 ≤ (e.state.arr "ps").getD k 0 ∧
      (e.state.arr "ps").getD k 0 < (e.state.arr "pe").getD k 0 ∧
      (e.state.arr "pe").getD k 0 ≤ σ.gv "n" ∧
      Clean σ ((e.state.arr "ps").getD k 0) ((e.state.arr "pe").getD k 0)) ∧
    (e.state.arr "ps").getD 0 0 = 0 ∧
    (∀ k : Nat, k < (e.state.gv "np").toNat → 0 < k →
      (σ.arr "t").getD ((e.state.arr "pe").getD (k - 1) 0).toNat 0 = 46 ∧
      (e.state.arr "ps").getD k 0 = (e.state.arr "pe").getD (k - 1) 0 + 1) ∧
    ((e.state.arr "pe").getD ((e.state.gv "np").toNat - 1) 0 = σ.gv "n" ∨
      (σ.arr "t").getD ((e.state.arr "pe").getD ((e.state.gv "np").toNat - 1) 0).toNat 0 = 40)

/-! ## Checks against the tests

The rule's scenario: `Fees.lateFee(int, int)` parses to the parts `Fees` and
`lateFee`.  Also: an empty part (`a..b`), the empty text, a text starting with
`(`, a `)` that is not last, nested parentheses, an empty signature (`f()`), a
`)` before any `(`, and a part that fails the identifier test (the oracle says
0).  `post` accepts the scenario's parts and rejects a part holding the dot, a
part running into the signature, and an empty part. -/

instance (σ : State) (a b : Int) : Decidable (Clean σ a b) := by unfold Clean; exact inferInstance
instance (σ : State) (e : Exit) : Decidable (spec.post σ e) := by unfold spec; exact inferInstance

def input (t : List Int) : State :=
  mkEntry prog (vals [("n", t.length)]) (arrs [("t", t)])

/-- `m`, `res` and the parts `(ps[k], pe[k])` after running `main` with the
oracle `hs` for the identifier tests, or `none` on a fault. -/
def result (t : List Int) (hs : List Int) : Option (Int × Int × List (Int × Int)) :=
  match runMain prog 5000 (input t) hs with
  | .done (.ok e, _) => some (e.state.gv "m", e.state.gv "res",
      (List.range (e.state.gv "np").toNat).map
        fun k => ((e.state.arr "ps").getD k 0, (e.state.arr "pe").getD k 0))
  | _ => none

/-- `Fees.lateFee(int, int)` -/
def scenario : List Int :=
  [70, 101, 101, 115, 46, 108, 97, 116, 101, 70, 101, 101,
    40, 105, 110, 116, 44, 32, 105, 110, 116, 41]

example : result scenario [1, 1] = some (1, 1, [(0, 4), (5, 12)]) := by decide
example : result scenario [1, 0] = some (1, 0, [(0, 4), (5, 12)]) := by decide
-- `a..b`
example : result [97, 46, 46, 98] [1] = some (1, 0, [(0, 1), (2, 2), (3, 4)]) := by decide
example : result [] [] = some (0, 0, []) := by decide
-- `(a)`, `a(b)c`, `a(b(c))`, `a)b`
example : result [40, 97, 41] [] = some (0, 0, []) := by decide
example : result [97, 40, 98, 41, 99] [] = some (0, 0, []) := by decide
example : result [97, 40, 98, 40, 99, 41, 41] [] = some (0, 0, []) := by decide
example : result [97, 41, 98] [] = some (0, 0, []) := by decide
-- `f()`, `a.b.c`
example : result [102, 40, 41] [1] = some (1, 1, [(0, 1)]) := by decide
example : result [97, 46, 98, 46, 99] [1, 1, 1] = some (1, 1, [(0, 1), (2, 3), (4, 5)]) := by decide

def final (np : Int) (ps pe : List Int) : Exit :=
  .ok ((((input scenario).updGVar "res" 1).updGVar "np" np).updArr "ps" ps |>.updArr "pe" pe)

example : spec.post (input scenario) (final 2 [0, 5] [4, 12]) := by decide
example : ¬ spec.post (input scenario) (final 1 [0] [5]) := by decide
example : ¬ spec.post (input scenario) (final 2 [0, 5] [4, 13]) := by decide
example : ¬ spec.post (input scenario) (final 1 [0] [0]) := by decide

/-! ## Proof -/

theorem gs (l : List Int) (i k : Nat) (v : Int) (hi : i < l.length) :
    (l.set i v)[k]?.getD 0 = if i = k then v else l[k]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : i = k
  · subst h; simp [hi]
  · simp [h]

/-! ### The parts -/

/-- No `.` in `t[a..b)`. -/
@[irreducible] def NoDot (t : List Int) (a b : Int) : Prop :=
  ∀ i : Nat, a ≤ i → (i : Int) < b → t[i]?.getD 0 ≠ 46

theorem nodot_empty (t : List Int) (a b : Int) (h : b ≤ a) : NoDot t a b := by
  unfold NoDot
  intro i h1 h2
  omega

theorem nodot_ext (t : List Int) (a b : Int) (hb : 0 ≤ b) (h : NoDot t a b)
    (hd : t[b.toNat]?.getD 0 ≠ 46) : NoDot t a (b + 1) := by
  unfold NoDot at h ⊢
  intro i h1 h2
  by_cases e : (i : Int) < b
  · exact h i h1 e
  · have : i = b.toNat := by omega
    subst this
    exact hd

/-- The `np` parts found so far, `t[ps[k]..pe[k])`: below `b`, without `.`, the first
starting at 0, each next one just after the `.` that ends the one before. -/
@[irreducible] def Split (t ps pe : List Int) (np b : Int) : Prop :=
  ∀ k : Nat, k < np.toNat →
    0 ≤ ps[k]?.getD 0 ∧ ps[k]?.getD 0 ≤ pe[k]?.getD 0 ∧ pe[k]?.getD 0 ≤ b ∧
    NoDot t (ps[k]?.getD 0) (pe[k]?.getD 0) ∧
    (k = 0 → ps[k]?.getD 0 = 0) ∧
    (0 < k → t[(pe[k - 1]?.getD 0).toNat]?.getD 0 = 46 ∧ ps[k]?.getD 0 = pe[k - 1]?.getD 0 + 1)

/-- The part being read starts at `s`: at 0, or just after the `.` that ends part `np - 1`. -/
@[irreducible] def Open (t pe : List Int) (np s : Int) : Prop :=
  (np = 0 → s = 0) ∧
    (0 < np → t[(pe[np.toNat - 1]?.getD 0).toNat]?.getD 0 = 46 ∧ s = pe[np.toNat - 1]?.getD 0 + 1)

theorem split_zero (t ps pe : List Int) (b : Int) : Split t ps pe 0 b := by
  unfold Split
  intro k hk
  exact absurd hk (by simp)

theorem open_zero (t pe : List Int) : Open t pe 0 0 := by
  unfold Open
  exact ⟨fun _ => rfl, fun h => absurd h (Int.lt_irrefl 0)⟩

theorem split_mono (t ps pe : List Int) (np b b' : Int) (hb : b ≤ b') (h : Split t ps pe np b) :
    Split t ps pe np b' := by
  unfold Split at h ⊢
  intro k hk
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h k hk
  exact ⟨h1, h2, by omega, h4, h5, h6⟩

theorem split_close (t ps pe : List Int) (np s e b b' : Int) (h0 : 0 ≤ np)
    (hl1 : np.toNat < ps.length) (hl2 : np.toNat < pe.length)
    (hsp : Split t ps pe np b) (ho : Open t pe np s) (hnd : NoDot t s e)
    (hs0 : 0 ≤ s) (hse : s ≤ e) (heb : e ≤ b') (hbb : b ≤ b') :
    Split t (ps.set np.toNat s) (pe.set np.toNat e) (np + 1) b' := by
  unfold Split at hsp ⊢
  unfold Open at ho
  intro k hk
  rw [gs _ _ _ _ hl1, gs _ _ _ _ hl2]
  by_cases e1 : np.toNat = k
  · subst e1
    rw [if_pos rfl, if_pos rfl]
    refine ⟨hs0, hse, heb, hnd, fun hk0 => ho.1 (by omega), fun hk0 => ?_⟩
    rw [gs _ _ _ _ hl2, if_neg (show ¬ np.toNat = np.toNat - 1 by omega)]
    exact ho.2 (by omega)
  · rw [if_neg e1, if_neg e1]
    have hk' : k < np.toNat := by omega
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsp k hk'
    refine ⟨h1, h2, by omega, h4, h5, fun hk0 => ?_⟩
    rw [gs _ _ _ _ hl2, if_neg (show ¬ np.toNat = k - 1 by omega)]
    exact h6 hk0

theorem open_dot (t pe : List Int) (np i : Int) (h0 : 0 ≤ np) (hl : np.toNat < pe.length)
    (hd : t[i.toNat]?.getD 0 = 46) : Open t (pe.set np.toNat i) (np + 1) (i + 1) := by
  unfold Open
  have e : (np + 1).toNat - 1 = np.toNat := by omega
  refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
  rw [e, gs _ _ _ _ hl, if_pos rfl]
  exact ⟨hd, rfl⟩

theorem clean_of (gv : GVar → Int) (contents : GAVar → List Int) (a b p0 : Int)
    (hbp : b ≤ p0) (hnd : NoDot (contents "t") a b)
    (hnp : ∀ i : Nat, (i : Int) < p0 →
      (contents "t")[i]?.getD 0 ≠ 40 ∧ (contents "t")[i]?.getD 0 ≠ 41) :
    Clean ⟨⟨gv, contents⟩, fun _ => 0⟩ a b := by
  unfold Clean
  unfold NoDot at hnd
  intro i hi hai
  simp only [State.arr, List.getD_eq_getElem?_getD]
  exact ⟨hnd i hai (by omega), (hnp i (by omega)).1, (hnp i (by omega)).2⟩

theorem post_pure (gv : GVar → Int) (contents : GAVar → List Int) (τ : State)
    (ps pe : List Int) (np p0 : Int)
    (hps : τ.arr "ps" = ps) (hpe : τ.arr "pe" = pe) (hnpv : τ.gv "np" = np)
    (hnp1 : 1 ≤ np) (hp0 : p0 ≤ gv "n")
    (hsp : Split (contents "t") ps pe np p0)
    (hne : ∀ k : Nat, k < np.toNat → ps[k]?.getD 0 < pe[k]?.getD 0)
    (hparen : ∀ i : Nat, (i : Int) < p0 →
      (contents "t")[i]?.getD 0 ≠ 40 ∧ (contents "t")[i]?.getD 0 ≠ 41)
    (hlast : pe[np.toNat - 1]?.getD 0 = p0)
    (hend : p0 = gv "n" ∨ (contents "t")[p0.toNat]?.getD 0 = 40) :
    spec.post ⟨⟨gv, contents⟩, fun _ => 0⟩ (.ok τ) := by
  unfold Split at hsp
  simp only [spec, Exit.state, State.arr, State.gv, List.getD_eq_getElem?_getD]
  simp only [State.arr, State.gv] at hps hpe hnpv
  rw [hps, hpe, hnpv]
  intro _
  refine ⟨hnp1, fun k hk => ?_, ?_, fun k hk hk0 => ?_, ?_⟩
  · obtain ⟨h1, -, h3, h4, -, -⟩ := hsp k hk
    exact ⟨h1, hne k hk, by omega, clean_of gv contents _ _ p0 h3 h4 hparen⟩
  · exact (hsp 0 (by omega)).2.2.2.2.1 rfl
  · exact (hsp k hk).2.2.2.2.2 hk0
  · rw [hlast]; exact hend

/-- The parts below `k` are non-empty. -/
@[irreducible] def NonEmpty (ps pe : List Int) (k : Int) : Prop :=
  ∀ k' : Nat, (k' : Int) < k → ps[k']?.getD 0 < pe[k']?.getD 0

theorem nonempty_zero (ps pe : List Int) : NonEmpty ps pe 0 := by
  unfold NonEmpty
  intro k' hk'
  omega

theorem nonempty_ext (ps pe : List Int) (k : Int) (hk : 0 ≤ k) (h : NonEmpty ps pe k)
    (hlt : ps[k.toNat]?.getD 0 < pe[k.toNat]?.getD 0) : NonEmpty ps pe (k + 1) := by
  unfold NonEmpty at h ⊢
  intro k' hk'
  by_cases e : (k' : Int) < k
  · exact h k' e
  · have : k' = k.toNat := by omega
    subst this
    exact hlt

/-! ### Loop invariants -/

/-- The search for the first parenthesis: none below `p`. -/
def L1 (γ : GlobalState) (τ : State) : Prop :=
  τ.glob = γ ∧ 0 ≤ τ.lv "p" ∧ τ.lv "p" ≤ γ.vars "n" ∧
    ∀ i : Nat, (i : Int) < τ.lv "p" → (γ.arrs "t")[i]?.getD 0 ≠ 40 ∧ (γ.arrs "t")[i]?.getD 0 ≠ 41

/-- The check of the signature: nothing but `q` and `go` changes. -/
def QInv (gv : GVar → Int) (contents : GAVar → List Int) (p0 : Int) (τ : State) : Prop :=
  τ.arr "t" = contents "t" ∧ τ.gv "n" = gv "n" ∧ τ.gv "m" = 0 ∧
    ((τ.arr "ps").length : Int) = gv "n" + 1 ∧ ((τ.arr "pe").length : Int) = gv "n" + 1 ∧
    τ.lv "p" = p0 ∧ 1 ≤ τ.lv "q"

/-- What `parts` needs: `m = 1`, and the head `t[0..p)` has no parenthesis and ends at the
end of the text or at `(`. -/
def PP (gv : GVar → Int) (contents : GAVar → List Int) (τ : State) : Prop :=
  τ.arr "t" = contents "t" ∧ τ.gv "n" = gv "n" ∧ τ.gv "m" = 1 ∧
    ((τ.arr "ps").length : Int) = gv "n" + 1 ∧ ((τ.arr "pe").length : Int) = gv "n" + 1 ∧
    ((contents "t").length : Int) = gv "n" ∧
    0 ≤ τ.lv "p" ∧ τ.lv "p" ≤ gv "n" ∧
    (∀ i : Nat, (i : Int) < τ.lv "p" →
      (contents "t")[i]?.getD 0 ≠ 40 ∧ (contents "t")[i]?.getD 0 ≠ 41) ∧
    (τ.lv "p" = gv "n" ∨ (contents "t")[(τ.lv "p").toNat]?.getD 0 = 40)

/-- `head.split('.')` so far: the parts closed below `i`, and the open one from `s`. -/
def SInv (gv : GVar → Int) (contents : GAVar → List Int) (p0 : Int) (τ : State) : Prop :=
  τ.arr "t" = contents "t" ∧ τ.gv "n" = gv "n" ∧ τ.lv "p" = p0 ∧
    ((τ.arr "ps").length : Int) = gv "n" + 1 ∧ ((τ.arr "pe").length : Int) = gv "n" + 1 ∧
    0 ≤ τ.lv "s" ∧ τ.lv "s" ≤ τ.lv "i" ∧ τ.lv "i" ≤ p0 ∧ 0 ≤ τ.gv "np" ∧
    τ.gv "np" ≤ τ.lv "i" ∧
    Split (contents "t") (τ.arr "ps") (τ.arr "pe") (τ.gv "np") (τ.lv "i") ∧
    Open (contents "t") (τ.arr "pe") (τ.gv "np") (τ.lv "s") ∧
    NoDot (contents "t") (τ.lv "s") (τ.lv "i")

/-- `path.some(...)` so far: while no part failed, the parts below `k` are non-empty. -/
def TInv (ps pe : List Int) (np : Int) (τ : State) : Prop :=
  τ.arr "ps" = ps ∧ τ.arr "pe" = pe ∧ τ.gv "np" = np ∧ 0 ≤ τ.lv "k" ∧ τ.lv "k" ≤ np ∧
    (τ.lv "bad" = 0 → NonEmpty ps pe (τ.lv "k"))

/-! ### The end of `main` -/

theorem fin_zero (σ₀ τ : State) (h : τ.gv "m" ≠ 1) :
    WpD prog.table (specContracts prog.table []) (IF (G "m" ==? 1) parts (G "res" ::= 0))
      (spec.post σ₀) τ := by
  wp_if h1
  · exfalso
    exact h (by first | exact h1 | exact h1.1 | (wp_eval at h1; exact h1))
  · wp_steps
    simp only [spec]
    wp_eval
  all_goals first | (intro hr; exfalso; omega) | trivial | skip

set_option maxHeartbeats 8000000 in
theorem fin_one (gv : GVar → Int) (contents : GAVar → List Int) (τ : State)
    (h : PP gv contents τ) :
    WpD prog.table (specContracts prog.table []) (IF (G "m" ==? 1) parts (G "res" ::= 0))
      (spec.post ⟨⟨gv, contents⟩, fun _ => 0⟩) τ := by
  obtain ⟨⟨gv1, ga1⟩, l1⟩ := τ
  obtain ⟨ht, hn, hm, hlps, hlpe, hlt, hp0, hpn, hparen, hend⟩ := h
  wp_eval at ht hn hm hlps hlpe hp0 hpn hparen hend
  wp_if h1
  · simp only [parts]
    wp_steps
    wp_while SInv gv contents (l1 "p")
    case init =>
      wp_eval [SInv]
      and_intros
      all_goals first | rfl | omega | assumption | skip
      all_goals first
        | exact split_zero _ _ _ _
        | exact open_zero _ _
        | exact nodot_empty _ _ _ (Int.le_refl _)
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨⟨gv2, ga2⟩, l2⟩ ⟨ht2, hn2, hp2, hlps2, hlpe2, hs0, hsi, hip, hnp0, hnpi, hsp2, ho2,
        hnd2⟩ hguard2
      wp_eval at ht2 hn2 hp2 hlps2 hlpe2 hs0 hsi hip hnp0 hnpi hsp2 ho2 hnd2 hguard2
      have hi0 : 0 ≤ l2 "i" := by omega
      have hbi : (l2 "i").toNat < (ga2 "t").length := by rw [ht2]; omega
      wp_step [hi0, hbi]
      wp_if h2
      · have hd : (contents "t")[(l2 "i").toNat]?.getD 0 = 46 := by
          rw [← ht2]; first | exact h2 | exact h2.2 | exact h2.2.2 | exact h2.1
        have hb1 : (gv2 "np").toNat < (ga2 "ps").length := by omega
        have hb2 : (gv2 "np").toNat < (ga2 "pe").length := by omega
        wp_steps [hnp0, hb1, hb2]
        wp_eval [SInv]
        and_intros
        all_goals first | rfl | omega | assumption | (simp only [List.length_set]; omega) | skip
        all_goals first
          | exact split_close _ _ _ _ _ _ _ _ hnp0 hb1 hb2 hsp2 ho2 hnd2 hs0 hsi (by omega) (by omega)
          | exact open_dot _ _ _ _ hnp0 hb2 hd
          | exact nodot_empty _ _ _ (Int.le_refl _)
      · have hd : (contents "t")[(l2 "i").toNat]?.getD 0 ≠ 46 := by
          rw [← ht2]; first | exact h2 | exact h2.2 | exact h2.2.2 | exact h2.1
        wp_steps
        wp_eval [SInv]
        and_intros
        all_goals first | rfl | omega | assumption | skip
        all_goals first
          | exact split_mono _ _ _ _ _ _ (by omega) hsp2
          | exact nodot_ext _ _ _ hi0 hnd2 hd
      all_goals first | omega | (wp_eval; omega) | (wp_eval [hi0, hbi]; done)
    case exit =>
      rintro ⟨⟨gv3, ga3⟩, l3⟩ ⟨ht3, hn3, hp3, hlps3, hlpe3, hs0, hsi, hip, hnp0, hnpi, hsp3, ho3,
        hnd3⟩ hguard3
      wp_eval at ht3 hn3 hp3 hlps3 hlpe3 hs0 hsi hip hnp0 hnpi hsp3 ho3 hnd3 hguard3
      have hi : l3 "i" = l3 "p" := by omega
      rw [hi] at hsp3 hnd3
      have hb1 : (gv3 "np").toNat < (ga3 "ps").length := by omega
      have hb2 : (gv3 "np").toNat < (ga3 "pe").length := by omega
      have hsp' := split_close (contents "t") (ga3 "ps") (ga3 "pe") (gv3 "np") (l3 "s") (l3 "p")
        (l3 "p") (l3 "p") hnp0 hb1 hb2 hsp3 ho3 hnd3 hs0 (by omega) (Int.le_refl _) (Int.le_refl _)
      have hle : ∀ k : Nat, k < (gv3 "np" + 1).toNat →
          ((ga3 "ps").set (gv3 "np").toNat (l3 "s"))[k]?.getD 0 ≤
            ((ga3 "pe").set (gv3 "np").toNat (l3 "p"))[k]?.getD 0 := by
        intro k hk
        have := hsp'
        unfold Split at this
        exact (this k hk).2.1
      have hlast : ((ga3 "pe").set (gv3 "np").toNat (l3 "p"))[(gv3 "np" + 1).toNat - 1]?.getD 0 =
          l3 "p" := by
        rw [show (gv3 "np" + 1).toNat - 1 = (gv3 "np").toNat by omega, gs _ _ _ _ hb2, if_pos rfl]
      have hparen' : ∀ i : Nat, (i : Int) < l3 "p" →
          (contents "t")[i]?.getD 0 ≠ 40 ∧ (contents "t")[i]?.getD 0 ≠ 41 := by
        rw [hp3]; exact hparen
      have hend' : l3 "p" = gv "n" ∨ (contents "t")[(l3 "p").toNat]?.getD 0 = 40 := by
        rw [hp3]; exact hend
      wp_steps [hnp0, hb1, hb2]
      wp_while TInv ((ga3 "ps").set (gv3 "np").toNat (l3 "s"))
        ((ga3 "pe").set (gv3 "np").toNat (l3 "p")) (gv3 "np" + 1)
      case init =>
        wp_eval [TInv]
        and_intros
        all_goals first | rfl | omega | skip
        all_goals first | exact nonempty_zero _ _ | (intro _; exact nonempty_zero _ _) | trivial
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨⟨gv4, ga4⟩, l4⟩ ⟨hps4, hpe4, hnp4, hk0, hknp, hne4⟩ hguard4
        wp_eval at hps4 hpe4 hnp4 hk0 hknp hne4 hguard4
        have hbk1 : (l4 "k").toNat < (ga4 "ps").length := by
          rw [hps4]; simp only [List.length_set]; omega
        have hbk2 : (l4 "k").toNat < (ga4 "pe").length := by
          rw [hpe4]; simp only [List.length_set]; omega
        wp_step [hk0, hbk1]
        wp_step [hk0, hbk2]
        wp_if h5
        · wp_steps
          wp_eval [TInv]
          and_intros
          all_goals first | rfl | omega | assumption | skip
          all_goals first | (intro hb; exfalso; omega) | trivial
        · have h5' : ¬ (ga4 "ps")[(l4 "k").toNat]?.getD 0 = (ga4 "pe")[(l4 "k").toNat]?.getD 0 := by
            first | exact h5 | exact h5.2 | exact h5.2.2 | exact h5.1
          rw [hps4, hpe4] at h5'
          wp_step
          first | (intro v; wp_if h6) | wp_if h6 | (wp_step; first | (intro v; wp_if h6) | wp_if h6)
          · wp_steps
            wp_eval [TInv]
            and_intros
            all_goals first | rfl | omega | assumption | skip
            all_goals first | (intro hb; exfalso; omega) | trivial
          · wp_steps
            wp_eval [TInv]
            and_intros
            all_goals first | rfl | omega | assumption | skip
            intro hb
            have hle' := hle (l4 "k").toNat (by omega)
            exact nonempty_ext _ _ _ hk0 (hne4 hb) (by omega)
        all_goals first | omega | (wp_eval; omega) | (wp_eval [hk0, hbk1, hbk2]; done)
      case exit =>
        rintro ⟨⟨gv5, ga5⟩, l5⟩ ⟨hps5, hpe5, hnp5, hk0, hknp, hne5⟩ hguard5
        wp_eval at hps5 hpe5 hnp5 hk0 hknp hne5 hguard5
        wp_if h7
        · have hb0 : l5 "bad" = 0 := by first | exact h7 | omega
          wp_steps
          refine post_pure gv contents _ _ _ (gv3 "np" + 1) (l3 "p") ?_ ?_ ?_ (by omega) (by omega)
            hsp' (fun k hk => by
              have hne := hne5 hb0
              unfold NonEmpty at hne
              exact hne k (by omega)) hparen' hlast hend'
          all_goals first
            | exact hps5 | exact hpe5 | exact hnp5
            | (wp_eval; first | exact hps5 | exact hpe5 | omega)
        · wp_steps
          simp only [spec]
          wp_eval
        all_goals first | (intro hr; exfalso; omega) | trivial | skip
  · exfalso
    exact h1 (by first | exact hm | omega)

/-! ## The theorem -/

set_option maxHeartbeats 8000000 in
theorem parseSymbolRef_ok : Holds spec prog := by
  refine holds_of_specs (specs := []) (fun p s hs => by simp [specOf] at hs)
    ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have lt := hlen "t"
  have lps := hlen "ps"
  have lpe := hlen "pe"
  simp [prog, findSize, evalExpr, IntBinOp.apply] at lt lps lpe
  simp only [spec] at hpre
  wp_eval at hpre
  obtain ⟨hn0, -⟩ := hpre
  have lt' : ((contents "t").length : Int) = gv "n" := by
    rw [lt]; exact Int.toNat_of_nonneg hn0
  have lps' : ((contents "ps").length : Int) = gv "n" + 1 := by
    rw [lps]; exact Int.toNat_of_nonneg (by omega)
  have lpe' : ((contents "pe").length : Int) = gv "n" + 1 := by
    rw [lpe]; exact Int.toNat_of_nonneg (by omega)
  simp only [main]
  wp_steps
  wp_while L1 ⟨gv, contents⟩
  case init =>
    wp_eval [L1]
    and_intros
    all_goals first | rfl | omega | (intro i hi; omega) | skip
  case guard => intro τ _; wp_eval
  case body =>
    rintro ⟨g, l⟩ ⟨hg, hp0, hpn, hnp⟩ hguard
    obtain rfl : g = ⟨gv, contents⟩ := hg
    wp_eval at hguard hp0 hpn hnp
    have hb : (l "p").toNat < (contents "t").length := by omega
    wp_step [hp0, hb]
    wp_if h
    · wp_steps
      wp_eval [L1]
      and_intros
      all_goals first | rfl | omega | exact hnp | skip
    · have h' : (contents "t")[(l "p").toNat]?.getD 0 ≠ 40 ∧
          (contents "t")[(l "p").toNat]?.getD 0 ≠ 41 := by
        first | exact h | omega | (simp only [not_or] at h; exact h)
      wp_steps
      wp_eval [L1]
      and_intros
      all_goals first | rfl | omega | skip
      intro i hi
      by_cases e : (i : Int) < l "p"
      · exact hnp i e
      · have : i = (l "p").toNat := by omega
        subst this
        exact h'
    all_goals first | omega | (wp_eval; omega) | (wp_eval [hp0, hb]; done)
  case exit =>
    rintro ⟨g, l⟩ ⟨hg, hp0, hpn, hnp⟩ hguard
    obtain rfl : g = ⟨gv, contents⟩ := hg
    wp_eval at hguard hp0 hpn hnp
    wp_step
    wp_if h1
    · wp_if h2
      · wp_step
        exact fin_one gv contents _ (by
          simp only [PP]
          wp_eval
          and_intros
          all_goals first | rfl | omega | assumption | exact hnp | exact Or.inl (by omega) | skip)
      · first
          | exact fin_zero _ _ (by first | (wp_eval; done) | (wp_eval; omega))
          | (wp_step; exact fin_zero _ _ (by first | (wp_eval; done) | (wp_eval; omega)))
      all_goals first | omega | (wp_eval; omega)
    · wp_if h3
      · have hb1 : (l "p").toNat < (contents "t").length := by omega
        have hn1 : 0 ≤ gv "n" - 1 := by omega
        have hb2 : (gv "n" - 1).toNat < (contents "t").length := by omega
        wp_step [hp0, hb1, hn1, hb2]
        wp_step [hp0, hb1, hn1, hb2]
        wp_step [hp0, hb1, hn1, hb2]
        wp_step [hp0, hb1, hn1, hb2]
        wp_if h4
        · have h40 : (contents "t")[(l "p").toNat]?.getD 0 = 40 := by
            first | exact h4.1 | exact h4.2.1 | exact h4.2.2.1 | omega
          wp_steps
          wp_while QInv gv contents (l "p")
          case init =>
            wp_eval [QInv]
            and_intros
            all_goals first | rfl | omega | assumption | skip
          case guard => intro τ _; wp_eval
          case body =>
            rintro ⟨⟨gq, aq⟩, lq⟩ ⟨htq, hnq, hmq, hlpsq, hlpeq, hpq, hq1⟩ hguardq
            wp_eval at htq hnq hmq hlpsq hlpeq hpq hq1 hguardq
            have hq0 : 0 ≤ lq "q" := by omega
            have hbq : (lq "q").toNat < (aq "t").length := by rw [htq]; omega
            wp_step [hq0, hbq]
            wp_if h5
            · wp_steps
              wp_eval [QInv]
              and_intros
              all_goals first | rfl | omega | assumption | skip
            · wp_steps
              wp_eval [QInv]
              and_intros
              all_goals first | rfl | omega | assumption | skip
            all_goals first | omega | (wp_eval; omega) | (wp_eval [hq0, hbq]; done)
          case exit =>
            rintro ⟨⟨gq, aq⟩, lq⟩ ⟨htq, hnq, hmq, hlpsq, hlpeq, hpq, hq1⟩ hguardq
            wp_eval at htq hnq hmq hlpsq hlpeq hpq hq1 hguardq
            wp_if h6
            · wp_step
              exact fin_one gv contents _ (by
                simp only [PP]
                wp_eval
                and_intros
                all_goals first | rfl | omega | assumption | (rw [hpq]; exact hnp) | exact Or.inr (by rw [hpq]; exact h40) | skip)
            · first
                | exact fin_zero _ _ (by first | (wp_eval; done) | (wp_eval; omega))
                | (wp_step; exact fin_zero _ _ (by first | (wp_eval; done) | (wp_eval; omega)))
            all_goals first | omega | (wp_eval; omega)
        · first
            | exact fin_zero _ _ (by first | (wp_eval; done) | (wp_eval; omega))
            | (wp_step; exact fin_zero _ _ (by first | (wp_eval; done) | (wp_eval; omega)))
        all_goals first | omega | (wp_eval; omega)
      · first
          | exact fin_zero _ _ (by first | (wp_eval; done) | (wp_eval; omega))
          | (wp_step; exact fin_zero _ _ (by first | (wp_eval; done) | (wp_eval; omega)))
      all_goals first | omega | (wp_eval; omega)
    all_goals first | omega | (wp_eval; omega)

end Leadline.ParseSymbolRef
