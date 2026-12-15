/-
Leadline dogfood run: `summarize` in `packages/core/src/state.ts` (copied
unchanged as `state.ts`), against the rule "The counts per state sum to the
number of entries" (pattern: conservation).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.Summarize

open LHL LHL.WP LHL.Interp

/-! ## Encoding

A `State` is one of the eight strings of `STATES`; it is used only as a key
of `counts`, so each state is its position in `STATES`: `proved` 0, `stale`
1, `missing` 2, `refuted` 3, `inconclusive` 4, `recheck-failed` 5, `orphaned`
6, `unresolved` 7.  The `readonly State[]` argument is the global array `ss`
of length `n`.

`counts` is a record of eight numbers, one per state: eight locals, each set
to 0.  `counts[s] += 1` adds one to the field that `s` names: a chain of
`IF`s on the code of `s`.  The returned object `{ ...counts, total:
states.length }` is nine global scalars, written when the loop ends; the
harness `main` calls `summarize` on all `n` states. -/

def summarize : Proc where
  params := ["n"]
  locals := ["proved", "stale", "missing", "refuted", "inconclusive", "recheckFailed",
    "orphaned", "unresolved", "i", "s"]
  body :=
    "proved" ::= 0 ;; "stale" ::= 0 ;; "missing" ::= 0 ;; "refuted" ::= 0 ;;
    "inconclusive" ::= 0 ;; "recheckFailed" ::= 0 ;; "orphaned" ::= 0 ;; "unresolved" ::= 0 ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? V "n")
      ("s" ::= A "ss" (V "i") ;;
        IF (V "s" ==? 0) ("proved" ::= V "proved" + 1)
        (IF (V "s" ==? 1) ("stale" ::= V "stale" + 1)
        (IF (V "s" ==? 2) ("missing" ::= V "missing" + 1)
        (IF (V "s" ==? 3) ("refuted" ::= V "refuted" + 1)
        (IF (V "s" ==? 4) ("inconclusive" ::= V "inconclusive" + 1)
        (IF (V "s" ==? 5) ("recheckFailed" ::= V "recheckFailed" + 1)
        (IF (V "s" ==? 6) ("orphaned" ::= V "orphaned" + 1)
        (WHEN (V "s" ==? 7) ("unresolved" ::= V "unresolved" + 1)))))))) ;;
        "i" ::= V "i" + 1) ;;
    G "proved" ::= V "proved" ;; G "stale" ::= V "stale" ;; G "missing" ::= V "missing" ;;
    G "refuted" ::= V "refuted" ;; G "inconclusive" ::= V "inconclusive" ;;
    G "recheckFailed" ::= V "recheckFailed" ;; G "orphaned" ::= V "orphaned" ;;
    G "unresolved" ::= V "unresolved" ;; G "total" ::= V "n"

def main : Proc where
  params := []
  locals := []
  body := CALL "summarize" [G "n"]

def prog : Program where
  ints := ["n", "proved", "stale", "missing", "refuted", "inconclusive", "recheckFailed",
    "orphaned", "unresolved", "total"]
  arrays := [("ss", G "n")]
  procs := [("main", main), ("summarize", summarize)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "The counts per state sum to the number of entries".
`Assumes: every state is one of the eight Leadline states`.

`pre`: `n ≥ 0` and every element of `ss` is a state code, `0..7`.
`post`: the eight counts sum to `total`, and `total` is the number of
states given, `n`. -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧
    ∀ k : Nat, k < (σ.arr "ss").length → 0 ≤ (σ.arr "ss").getD k 0 ∧ (σ.arr "ss").getD k 0 ≤ 7
  post := fun σ e =>
    e.state.gv "proved" + e.state.gv "stale" + e.state.gv "missing" + e.state.gv "refuted" +
      e.state.gv "inconclusive" + e.state.gv "recheckFailed" + e.state.gv "orphaned" +
      e.state.gv "unresolved" = e.state.gv "total" ∧
    e.state.gv "total" = σ.gv "n"

/-! ## Checks against the tests

The rule's scenario: "proved, proved, stale, missing, orphaned" sums to 5
with 2 proved.  The interpreter runs the encoding on it and on the empty
list; `post` accepts the expected output and rejects a wrong total. -/

def input (ss : List Int) : State :=
  mkEntry prog (vals [("n", ss.length)]) (arrs [("ss", ss)])

/-- The nine output globals, in the order of the returned object. -/
def outNames : List GVar := ["proved", "stale", "missing", "refuted", "inconclusive",
  "recheckFailed", "orphaned", "unresolved", "total"]

/-- The nine outputs after running `main` on `ss`, or `none` on a fault. -/
def result (ss : List Int) : Option (List Int) :=
  match runMain prog 500 (input ss) [] with
  | .done (.ok e, _) => some (outNames.map (e.state.gv ·))
  | _ => none

example : result [0, 0, 1, 2, 6] = some [2, 1, 1, 0, 0, 0, 1, 0, 5] := by decide
example : result [] = some [0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide
example : result [7, 5, 3, 4] = some [0, 0, 0, 1, 1, 1, 0, 1, 4] := by decide

def outputs (σ : State) (vs : List Int) : State :=
  (outNames.zip vs).foldl (fun τ p => τ.updGVar p.1 p.2) σ

example : spec.post (input [0, 0, 1, 2, 6]) (.ok (outputs (input [0, 0, 1, 2, 6]) [2, 1, 1, 0, 0, 0, 1, 0, 5])) := by
  simp only [spec]; decide
example : ¬ spec.post (input [0, 0, 1, 2, 6]) (.ok (outputs (input [0, 0, 1, 2, 6]) [2, 1, 1, 0, 0, 0, 1, 0, 4])) := by
  simp only [spec]; decide

/-! ## Proof -/

/-- The sum of the eight counters of a state. -/
def total8 (τ : State) : Int :=
  τ.lv "proved" + τ.lv "stale" + τ.lv "missing" + τ.lv "refuted" + τ.lv "inconclusive" +
    τ.lv "recheckFailed" + τ.lv "orphaned" + τ.lv "unresolved"

/-- Every state in `xs` is a code `0..7`. -/
def Codes (xs : List Int) : Prop :=
  ∀ k : Nat, k < xs.length → 0 ≤ xs.getD k 0 ∧ xs.getD k 0 ≤ 7

def summarizeSpec : Contract :=
  .void
    (fun i => 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ (i.1.arrs "ss").length ∧ Codes (i.1.arrs "ss"))
    fun i γ' =>
      γ'.vars "proved" + γ'.vars "stale" + γ'.vars "missing" + γ'.vars "refuted" +
        γ'.vars "inconclusive" + γ'.vars "recheckFailed" + γ'.vars "orphaned" +
        γ'.vars "unresolved" = γ'.vars "total" ∧ γ'.vars "total" = i.2.headD 0

def specs : List (PName × Contract) := [("summarize", summarizeSpec)]

/-- Loop invariant: the counters sum to the number of states read; globals unchanged. -/
def inv (γ : GlobalState) (n : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "n" = n ∧ 0 ≤ τ.lv "i" ∧ τ.lv "i" ≤ n ∧ total8 τ = τ.lv "i"

theorem body_summarize :
    ProcWp (specContracts prog.table specs) summarizeSpec prog.table "summarize" := by
  refine ⟨summarize, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [n], _ =>
    obtain ⟨hn, hnl, hcodes⟩ := hpre
    simp only [List.headD_cons] at hn hnl hcodes
    simp only [summarize, summarizeSpec]
    wp_steps
    wp_while inv γ n
    case init =>
      simp only [inv, total8]; wp_eval
      omega
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨γ', l⟩ ⟨hgl, hnv, hi0, hin, hsum⟩ hg
      obtain rfl : γ = γ' := hgl.symm
      simp only [total8] at hsum
      wp_eval at hg hnv hi0 hin hsum
      have hb : (l "i").toNat < (γ.arrs "ss").length := by omega
      have hc := hcodes (l "i").toNat hb
      simp only [List.getD_eq_getElem?_getD] at hc
      wp_step [hi0, hb]
      repeat' wp_if h
      all_goals (wp_steps; wp_eval [inv, total8]; and_intros; all_goals first | rfl | omega | skip)
      all_goals omega
    case exit =>
      rintro ⟨γ', l⟩ ⟨hgl, hnv, hi0, hin, hsum⟩ hg
      obtain rfl : γ' = γ := hgl
      simp only [total8] at hsum
      wp_eval at hg hnv hi0 hin hsum
      wp_steps
      wp_eval
      omega

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_summarize
  · cases hs

/-! ## The theorem -/

theorem summarize_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hss := hlen "ss"
  simp [prog, findSize, evalExpr] at hss
  simp only [spec] at hpre
  obtain ⟨hn, hrange⟩ := hpre
  wp_eval at hn hrange
  have hc : ((contents ⟨"ss"⟩).length : Int) = gv ⟨"n"⟩ := by
    rw [hss]; exact Int.toNat_of_nonneg hn
  simp only [main]
  wp_call
  case pre =>
    wp_eval
    refine ⟨hn, by omega, fun k hk => hrange k (by (try split at hk) <;> omega)⟩
  case post =>
    intro γ₁ ⟨hsum, htot⟩
    simp only [spec]
    wp_eval at hsum htot ⊢
    exact ⟨hsum, htot⟩

end Leadline.Summarize
