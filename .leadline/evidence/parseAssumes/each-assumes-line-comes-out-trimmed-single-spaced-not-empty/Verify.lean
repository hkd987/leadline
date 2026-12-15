/-
Leadline dogfood run: `parseAssumes` in `packages/core/src/text.ts` (copied
unchanged as `text.ts`), against the rule "Each Assumes line comes out trimmed,
single-spaced and not empty" (pattern: bounds).
-/
import LHL.Notation
import LHL.WfCheck
import LHL.WP.WPHelpers
import LHL.WP.WPSoundAndComplete
import LHL.Interp.Entry

namespace Leadline.ParseAssumes

open LHL LHL.WP LHL.Interp

/-! ## Encoding

A string is a global array of its UTF-16 code units, with its length.  The
description is `t` (length `n`).

`description.split(/\r?\n/u)` followed by `.map((line) => line.trim())`: the
scan in `parseAssumes` ends a line at each line feed (10) and at the end of
`t` (`unitAt` gives 10 at `i = n`).  A carriage return before a line feed stays
in the line here, where `split` drops it; `trim()` removes it either way, and
nothing below reads a line's end (next paragraph).

`.filter((line) => ASSUMES.test(line))` with `ASSUMES = /^assumes:\s*/iu`:
`lineStart` finds the first unit of the line that is not white space (`a`, the
start of the trimmed line), and `isAssumes` tests whether the eight units from
`a` are `assumes:` without regard to case.  Under the `i` and `u` flags those
units match `a`/`A`, `s`/`S`/`ſ` (U+017F), `u`/`U`, `m`/`M`, `e`/`E` and `:`
(checked over every code point with Node).  `\s*` matches the empty string, and
the eighth unit, `:`, is not white space, so the test on the trimmed line is the
same as this test on the untrimmed one from `a`.

`.map((line) => normalizeRuleText(line.replace(ASSUMES, '')))`, where
`normalizeRuleText(x)` is `x.normalize('NFC').replace(/\s+/gu, ' ').trim()`:
`normLine` does not encode `normalize('NFC')`.  Its result is any string: a
`HAVOC` length `len` and a `HAVOC` unit for each position, whatever the line
was.  Runs where that length exceeds `K` are cut (`STOP`); `K` is any size.
The rest of `normalizeRuleText` is as in its own proof: the first loop copies
the units into `tmp`, writing one 32 for the first unit of each maximal run of
white space (`isWs`: what `\s` matches and `trim()` removes), and the next two
loops skip white space at the front and back of `tmp[0..j)`.

`.filter((line) => line.length > 0)`: only a result `tmp[a..b)` with `b > a` is
kept.  It is copied to `out[m..m + b - a)`, and `st[cnt]`, `en[cnt]` hold its
start and end in `out`; `cnt` counts the results.  Runs whose output would pass
`out`'s size `N` are cut (`STOP`); `N` is any size.  `st` and `en` have `n + 1`
places, one per line at most. -/

/-- `\s` in a JavaScript regular expression, and what `String.prototype.trim` removes. -/
def isWs (e : Expr) : BExpr :=
  (e ==? 9) ||? (e ==? 10) ||? (e ==? 11) ||? (e ==? 12) ||? (e ==? 13) ||? (e ==? 32) ||?
  (e ==? 160) ||? (e ==? 5760) ||? ((e >=? 8192) &&? (e <=? 8202)) ||? (e ==? 8232) ||?
  (e ==? 8233) ||? (e ==? 8239) ||? (e ==? 8287) ||? (e ==? 12288) ||? (e ==? 65279)

/-- `s`, `S` and `ſ` (U+017F), which `/s/iu` matches. -/
def sLetter (e : Expr) : BExpr := (e ==? 115) ||? (e ==? 83) ||? (e ==? 383)

/-- `/^assumes:/iu` on the eight units `c0 … c7`. -/
def prefixOk (c0 c1 c2 c3 c4 c5 c6 c7 : Expr) : BExpr :=
  ((c0 ==? 97) ||? (c0 ==? 65)) &&? sLetter c1 &&? sLetter c2 &&?
    ((c3 ==? 117) ||? (c3 ==? 85)) &&? ((c4 ==? 109) ||? (c4 ==? 77)) &&?
    ((c5 ==? 101) ||? (c5 ==? 69)) &&? sLetter c6 &&? (c7 ==? 58)

/-- The unit `t[i]`, or a line feed at `i = n`. -/
def unitAt : Proc where
  params := ["i", "n"]
  locals := []
  body := IF (V "i" <? V "n") (RETURN (A "t" (V "i"))) (RETURN 10)

/-- The first unit of `t[a..e)` that is not white space, or `e`. -/
def lineStart : Proc where
  params := ["a", "e"]
  locals := ["c", "done"]
  body :=
    "done" ::= 0 ;;
    WHILE ((V "a" <? V "e") &&? (V "done" ==? 0))
      ("c" ::= A "t" (V "a") ;; IF (isWs (V "c")) ("a" ::= V "a" + 1) ("done" ::= 1)) ;;
    RETURN (V "a")

/-- Whether the trimmed line starting at `a` (and ending at most at `e`) starts with
`assumes:`: 1 or 0. -/
def isAssumes : Proc where
  params := ["a", "e"]
  locals := ["c0", "c1", "c2", "c3", "c4", "c5", "c6", "c7", "r"]
  body :=
    "r" ::= 0 ;;
    WHEN (V "e" - V "a" >=? 8)
      ("c0" ::= A "t" (V "a") ;; "c1" ::= A "t" (V "a" + 1) ;; "c2" ::= A "t" (V "a" + 2) ;;
        "c3" ::= A "t" (V "a" + 3) ;; "c4" ::= A "t" (V "a" + 4) ;; "c5" ::= A "t" (V "a" + 5) ;;
        "c6" ::= A "t" (V "a" + 6) ;; "c7" ::= A "t" (V "a" + 7) ;;
        WHEN (prefixOk (V "c0") (V "c1") (V "c2") (V "c3") (V "c4") (V "c5") (V "c6") (V "c7"))
          ("r" ::= 1)) ;;
    RETURN (V "r")

/-- `normalizeRuleText` of the line, on any result of `normalize('NFC')`, kept when not
empty. -/
def normLine : Proc where
  params := []
  locals := ["len", "i", "j", "run", "c", "a", "b", "done", "k"]
  body :=
    HAVOC "len" ;;
    WHEN ((V "len" <? 0) ||? (V "len" >? G "K")) STOP ;;
    "i" ::= 0 ;; "j" ::= 0 ;; "run" ::= 0 ;;
    WHILE (V "i" <? V "len")
      (HAVOC "c" ;;
        IF (isWs (V "c"))
          (WHEN (V "run" ==? 0) (A "tmp" (V "j") ::= 32 ;; "j" ::= V "j" + 1) ;; "run" ::= 1)
          (A "tmp" (V "j") ::= V "c" ;; "j" ::= V "j" + 1 ;; "run" ::= 0) ;;
        "i" ::= V "i" + 1) ;;
    "a" ::= 0 ;; "done" ::= 0 ;;
    WHILE (V "a" <? V "j" &&? V "done" ==? 0)
      ("c" ::= A "tmp" (V "a") ;;
        IF (isWs (V "c")) ("a" ::= V "a" + 1) ("done" ::= 1)) ;;
    "b" ::= V "j" ;; "done" ::= 0 ;;
    WHILE (V "b" >? V "a" &&? V "done" ==? 0)
      ("c" ::= A "tmp" (V "b" - 1) ;;
        IF (isWs (V "c")) ("b" ::= V "b" - 1) ("done" ::= 1)) ;;
    WHEN (V "b" >? V "a")
      (WHEN (G "m" + (V "b" - V "a") >? G "N") STOP ;;
        A "st" (G "cnt") ::= G "m" ;;
        "k" ::= 0 ;;
        WHILE (V "k" <? V "b" - V "a")
          (A "out" (G "m" + V "k") ::= A "tmp" (V "a" + V "k") ;; "k" ::= V "k" + 1) ;;
        G "m" ::= G "m" + (V "b" - V "a") ;;
        A "en" (G "cnt") ::= G "m" ;;
        G "cnt" ::= G "cnt" + 1)

/-- The line `t[ls..e)`: kept and normalized when it is an `Assumes:` line. -/
def endLine : Proc where
  params := ["ls", "e"]
  locals := ["a", "r"]
  body :=
    "a" ::= CALL "lineStart" [V "ls", V "e"] ;;
    "r" ::= CALL "isAssumes" [V "a", V "e"] ;;
    WHEN (V "r" ==? 1) (CALL "normLine" [])

/-- `parseAssumes` on `t[0..n)`: the result is `cnt` strings, the `j`-th being
`out[st[j]..en[j])`. -/
def parseAssumes : Proc where
  params := ["n"]
  locals := ["i", "ls", "c"]
  body :=
    G "m" ::= 0 ;; G "cnt" ::= 0 ;; "i" ::= 0 ;; "ls" ::= 0 ;;
    WHILE (V "i" <=? V "n")
      ("c" ::= CALL "unitAt" [V "i", V "n"] ;;
        WHEN (V "c" ==? 10) (CALL "endLine" [V "ls", V "i"] ;; "ls" ::= V "i" + 1) ;;
        "i" ::= V "i" + 1)

def main : Proc where
  params := []
  locals := []
  body := CALL "parseAssumes" [G "n"]

def prog : Program where
  ints := ["n", "K", "N", "m", "cnt"]
  arrays := [("t", G "n"), ("tmp", G "K"), ("out", G "N"), ("st", G "n" + 1), ("en", G "n" + 1)]
  procs := [("main", main), ("parseAssumes", parseAssumes), ("unitAt", unitAt),
    ("endLine", endLine), ("lineStart", lineStart), ("isAssumes", isAssumes),
    ("normLine", normLine)]
  main := "main"

example : checkProgram prog = true := by decide

/-! ## Specification

Rule: "Each Assumes line comes out trimmed, single-spaced and not empty".
`Assumes: the rule description is any string`.

`pre`: `n ≥ 0`, and the sizes `K` and `N` are at least 0; the code units are any
integers.  `post`: every result `out[st[j]..en[j])` with `j < cnt` is not empty
(`st[j] < en[j]`) and `Clean`: no white space at either end, and no white space
inside but single U+0020 spaces. -/

/-- The set `isWs` tests, as a proposition. -/
def IsWs (c : Int) : Prop :=
  c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 32 ∨ c = 160 ∨ c = 5760 ∨
    (8192 ≤ c ∧ c ≤ 8202) ∨ c = 8232 ∨ c = 8233 ∨ c = 8239 ∨ c = 8287 ∨ c = 12288 ∨ c = 65279

/-- `xs[s..e)` is trimmed and single-spaced: its first and last units are not white space,
the only white space in it is U+0020, and no two spaces touch. -/
def Clean (xs : List Int) (s e : Nat) : Prop :=
  (∀ k, k < e → s ≤ k → IsWs (xs[k]?.getD 0) → xs[k]?.getD 0 = 32) ∧
    (∀ k, k < e → s ≤ k → k + 1 < e → xs[k]?.getD 0 = 32 → xs[k + 1]?.getD 0 ≠ 32) ∧
    ¬ IsWs (xs[s]?.getD 0) ∧ ¬ IsWs (xs[e - 1]?.getD 0)

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧ 0 ≤ σ.gv "K" ∧ 0 ≤ σ.gv "N"
  post := fun _ e =>
    0 ≤ e.state.gv "cnt" ∧
      ∀ j, j < (e.state.gv "cnt").toNat →
        0 ≤ (e.state.arr "st")[j]?.getD 0 ∧
          (e.state.arr "st")[j]?.getD 0 < (e.state.arr "en")[j]?.getD 0 ∧
          Clean (e.state.arr "out") ((e.state.arr "st")[j]?.getD 0).toNat
            ((e.state.arr "en")[j]?.getD 0).toNat

/-! ## Checks against the tests

The rule's scenario: three lines start with `Assumes:` in some case; the third
is empty after the prefix and is dropped; the line without the prefix is not
read.  The `HAVOC` values are each kept line's text after the prefix (NFC leaves
these unchanged): its length, then its units.  Also: `ſ` in the prefix, a CRLF
line break, a prefix without its colon, white space only after the prefix, an
NFC result with a tab and a line feed inside, and the empty description.  `post`
accepts two clean results and rejects a double space and an empty result. -/

def codes (s : String) : List Int := s.toList.map (fun c => (c.toNat : Int))

def input (ts : List Int) (K N : Int) : State :=
  mkEntry prog (vals [("n", ts.length), ("K", K), ("N", N)]) (arrs [("t", ts)])

/-- The result strings after running `main`. -/
def lines (e : Exit) : List (List Int) :=
  (List.range (e.state.gv "cnt").toNat).map fun j =>
    let s := ((e.state.arr "st")[j]?.getD 0).toNat
    let f := ((e.state.arr "en")[j]?.getD 0).toNat
    ((e.state.arr "out").drop s).take (f - s)

def result (ts : List Int) (K N : Int) (hs : List Int) : Option (List (List Int)) :=
  match runMain prog 100000 (input ts K N) hs with
  | .done (.ok e, _) => some (lines e)
  | _ => none

/-- The `HAVOC` values for kept lines with these texts. -/
def oracle (xs : List String) : List Int :=
  xs.flatMap fun x => (x.length : Int) :: codes x

set_option maxRecDepth 100000 in
example : result (codes ("Assumes:   capCents  is zero or greater\n  assumes: the balance is whole\n" ++
      "ASSUMES:\nThe fee is monthly")) 30 100
      (oracle ["capCents  is zero or greater", "the balance is whole", ""]) =
    some [codes "capCents is zero or greater", codes "the balance is whole"] := by decide
example : result (codes "aſſumeS: x") 5 10 (oracle ["x"]) = some [codes "x"] := by decide
example : result (codes "Assumes: a\r\nassumes:b") 5 10 (oracle ["a", "b"]) =
    some [codes "a", codes "b"] := by decide
example : result (codes "Assumes a") 5 10 [] = some [] := by decide
example : result (codes "  Assumes:  \t ") 5 10 (oracle [""]) = some [] := by decide
example : result (codes "Assumes:x") 8 10 [6, 32, 97, 9, 10, 98, 32] = some [[97, 32, 98]] := by
  decide
example : result [] 0 0 [] = some [] := by decide

def final (os sts ens : List Int) : State :=
  ((((input [] 0 0).updGVar "cnt" sts.length).updArr "out" os).updArr "st" sts).updArr "en" ens

set_option synthInstance.maxSize 100000 in
example : spec.post (input [] 0 0) (.ok (final (codes "abc d") [0, 2] [2, 5])) := by
  simp only [spec, Clean, IsWs]; decide
set_option synthInstance.maxSize 100000 in
example : ¬ spec.post (input [] 0 0) (.ok (final (codes "a  b") [0] [4])) := by
  simp only [spec, Clean, IsWs]; decide
set_option synthInstance.maxSize 100000 in
example : ¬ spec.post (input [] 0 0) (.ok (final (codes "ab") [0, 2] [2, 2])) := by
  simp only [spec, Clean, IsWs]; decide

/-! ## Proof -/

theorem gs (l : List Int) (i k : Nat) (v : Int) (hi : i < l.length) :
    (l.set i v)[k]?.getD 0 = if i = k then v else l[k]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : i = k
  · subst h; simp [hi]
  · simp [h]

theorem ws32 : IsWs 32 := by unfold IsWs; omega

/-- Collapsed: every unit of `xs[0..m)` is a space or not white space, and no two spaces touch. -/
@[irreducible] def Sp (xs : List Int) (m : Nat) : Prop :=
  (∀ k, k < m → xs[k]?.getD 0 = 32 ∨ ¬ IsWs (xs[k]?.getD 0)) ∧
    (∀ k, k + 1 < m → xs[k]?.getD 0 = 32 → xs[k + 1]?.getD 0 ≠ 32)

theorem sp_zero (xs : List Int) : Sp xs 0 := by
  unfold Sp; exact ⟨fun k hk => absurd hk (by omega), fun k hk => absurd hk (by omega)⟩

theorem sp_push (xs : List Int) (j m : Nat) (v : Int) (hj : j < xs.length) (hsp : Sp xs j)
    (hv : v = 32 ∨ ¬ IsWs v) (hadj : v = 32 → j = 0 ∨ xs[j - 1]?.getD 0 ≠ 32) (hm : m = j + 1) :
    Sp (xs.set j v) m := by
  subst hm
  unfold Sp at hsp ⊢
  refine ⟨fun k hk => ?_, fun k hk h32 => ?_⟩
  · rw [gs _ _ _ _ hj]
    by_cases e : j = k
    · rw [if_pos e]; exact hv
    · rw [if_neg e]; exact hsp.1 k (by omega)
  · rw [gs _ _ _ _ hj] at h32
    rw [gs _ _ _ _ hj]
    by_cases e1 : j = k
    · omega
    · rw [if_neg e1] at h32
      by_cases e2 : j = k + 1
      · rw [if_pos e2]
        intro hv32
        rcases hadj hv32 with h0 | hne
        · omega
        · apply hne
          rw [show j - 1 = k by omega]
          exact h32
      · rw [if_neg e2]; exact hsp.2 k (by omega) h32

/-- A result copied from a collapsed `tmp[a..b)` whose ends are not white space is clean. -/
theorem clean_of_copy (out tmp : List Int) (a b j m e : Nat) (hab : a < b) (hbj : b ≤ j)
    (hsp : Sp tmp j) (ha : ¬ IsWs (tmp[a]?.getD 0)) (hb : ¬ IsWs (tmp[b - 1]?.getD 0))
    (hc : ∀ q, q < b - a → out[m + q]?.getD 0 = tmp[a + q]?.getD 0) (he : e = m + (b - a)) :
    Clean out m e := by
  subst he
  unfold Sp at hsp
  have hc' : ∀ k, m ≤ k → k < m + (b - a) → out[k]?.getD 0 = tmp[a + (k - m)]?.getD 0 := by
    intro k h1 h2
    have := hc (k - m) (by omega)
    rwa [show m + (k - m) = k by omega] at this
  unfold Clean
  refine ⟨fun k hk hmk hw => ?_, fun k hk hmk hk1 h32 => ?_, ?_, ?_⟩
  · rw [hc' k hmk hk] at hw ⊢
    rcases hsp.1 (a + (k - m)) (by omega) with h | h
    · exact h
    · exact absurd hw h
  · rw [hc' k hmk (by omega)] at h32
    rw [hc' (k + 1) (by omega) hk1, show a + (k + 1 - m) = a + (k - m) + 1 by omega]
    exact hsp.2 (a + (k - m)) (by omega) h32
  · rw [hc' m (Nat.le_refl _) (by omega), show a + (m - m) = a by omega]; exact ha
  · rw [hc' (m + (b - a) - 1) (by omega) (by omega),
      show a + (m + (b - a) - 1 - m) = b - 1 by omega]
    exact hb

theorem clean_congr (xs ys : List Int) (s e : Nat) (h : Clean xs s e) (hse : s < e)
    (hy : ∀ k, k < e → ys[k]?.getD 0 = xs[k]?.getD 0) : Clean ys s e := by
  unfold Clean at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun k hk hsk hw => ?_, fun k hk hsk hk1 h32 => ?_, ?_, ?_⟩
  · rw [hy k hk] at hw ⊢; exact h1 k hk hsk hw
  · rw [hy k hk] at h32; rw [hy (k + 1) hk1]; exact h2 k hk hsk hk1 h32
  · rw [hy s hse]; exact h3
  · rw [hy (e - 1) (by omega)]; exact h4

/-- The results so far: `out[st[j]..en[j])` for `j < c`, each clean and inside `out[0..m)`. -/
@[irreducible] def Good (out st en : List Int) (c : Nat) (m : Int) : Prop :=
  ∀ j, j < c → 0 ≤ st[j]?.getD 0 ∧ st[j]?.getD 0 < en[j]?.getD 0 ∧ en[j]?.getD 0 ≤ m ∧
    Clean out (st[j]?.getD 0).toNat (en[j]?.getD 0).toNat

theorem good_zero (out st en : List Int) (c : Nat) (m : Int) (hc : c = 0) :
    Good out st en c m := by
  subst hc; unfold Good; intro j hj; exact absurd hj (by omega)

theorem good_ext (out out' st en : List Int) (c c' : Nat) (m m' : Int)
    (hg : Good out st en c m) (hc1 : c < st.length) (hc2 : c < en.length)
    (hm0 : 0 ≤ m) (hmm : m < m')
    (hagree : ∀ k, k < m.toNat → out'[k]?.getD 0 = out[k]?.getD 0)
    (hclean : Clean out' m.toNat m'.toNat) (hc' : c' = c + 1) :
    Good out' (st.set c m) (en.set c m') c' m' := by
  subst hc'
  unfold Good at hg ⊢
  intro j hj
  rw [gs _ _ _ _ hc1, gs _ _ _ _ hc2]
  by_cases e : c = j
  · rw [if_pos e, if_pos e]; exact ⟨hm0, hmm, Int.le_refl _, hclean⟩
  · rw [if_neg e, if_neg e]
    obtain ⟨h1, h2, h3, h4⟩ := hg j (by omega)
    exact ⟨h1, h2, by omega, clean_congr _ _ _ _ h4 (by omega) (fun k hk => hagree k (by omega))⟩

theorem good_parts (out st en : List Int) (c : Nat) (m : Int) (h : Good out st en c m) (j : Nat)
    (hj : j < c) : 0 ≤ st[j]?.getD 0 ∧ st[j]?.getD 0 < en[j]?.getD 0 ∧
      Clean out (st[j]?.getD 0).toNat (en[j]?.getD 0).toNat := by
  unfold Good at h; obtain ⟨h1, h2, _, h4⟩ := h j hj; exact ⟨h1, h2, h4⟩

/-- The globals between lines: the sizes, and the results so far. -/
@[irreducible] def Inv (γ : GlobalState) : Prop :=
  0 ≤ γ.vars "n" ∧ 0 ≤ γ.vars "K" ∧ 0 ≤ γ.vars "N" ∧
    (γ.arrs "t").length = (γ.vars "n").toNat ∧ (γ.arrs "tmp").length = (γ.vars "K").toNat ∧
    (γ.arrs "out").length = (γ.vars "N").toNat ∧
    (γ.arrs "st").length = (γ.vars "n").toNat + 1 ∧ (γ.arrs "en").length = (γ.vars "n").toNat + 1 ∧
    0 ≤ γ.vars "m" ∧ γ.vars "m" ≤ γ.vars "N" ∧ 0 ≤ γ.vars "cnt" ∧
    Good (γ.arrs "out") (γ.arrs "st") (γ.arrs "en") (γ.vars "cnt").toNat (γ.vars "m")

theorem inv_mk (γ : GlobalState) (h1 : 0 ≤ γ.vars "n") (h2 : 0 ≤ γ.vars "K") (h3 : 0 ≤ γ.vars "N")
    (h4 : (γ.arrs "t").length = (γ.vars "n").toNat)
    (h5 : (γ.arrs "tmp").length = (γ.vars "K").toNat)
    (h6 : (γ.arrs "out").length = (γ.vars "N").toNat)
    (h7 : (γ.arrs "st").length = (γ.vars "n").toNat + 1)
    (h8 : (γ.arrs "en").length = (γ.vars "n").toNat + 1)
    (h9 : 0 ≤ γ.vars "m") (h10 : γ.vars "m" ≤ γ.vars "N") (h11 : 0 ≤ γ.vars "cnt")
    (h12 : Good (γ.arrs "out") (γ.arrs "st") (γ.arrs "en") (γ.vars "cnt").toNat (γ.vars "m")) :
    Inv γ := by
  unfold Inv; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem inv_parts (γ : GlobalState) (h : Inv γ) :
    0 ≤ γ.vars "n" ∧ 0 ≤ γ.vars "K" ∧ 0 ≤ γ.vars "N" ∧
    (γ.arrs "t").length = (γ.vars "n").toNat ∧ (γ.arrs "tmp").length = (γ.vars "K").toNat ∧
    (γ.arrs "out").length = (γ.vars "N").toNat ∧
    (γ.arrs "st").length = (γ.vars "n").toNat + 1 ∧ (γ.arrs "en").length = (γ.vars "n").toNat + 1 ∧
    0 ≤ γ.vars "m" ∧ γ.vars "m" ≤ γ.vars "N" ∧ 0 ≤ γ.vars "cnt" ∧
    Good (γ.arrs "out") (γ.arrs "st") (γ.arrs "en") (γ.vars "cnt").toNat (γ.vars "m") := by
  unfold Inv at h; exact h

theorem inv_frame (γ g : GlobalState) (h : Inv γ) (hv : g.vars = γ.vars)
    (ht : (g.arrs "t").length = (γ.arrs "t").length)
    (htmp : (g.arrs "tmp").length = (γ.arrs "tmp").length)
    (ho : g.arrs "out" = γ.arrs "out") (hs : g.arrs "st" = γ.arrs "st")
    (he : g.arrs "en" = γ.arrs "en") : Inv g := by
  unfold Inv at h ⊢
  rw [hv, ho, hs, he, ht, htmp]; exact h

def unitAtSpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ i.2.tail.headD 0 ∧
      i.2.tail.headD 0 = (i.1.arrs "t").length)
    fun i _ γ' => γ' = i.1

def lineStartSpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ i.2.tail.headD 0 ∧
      i.2.tail.headD 0 ≤ (i.1.arrs "t").length)
    fun i v γ' => γ' = i.1 ∧ i.2.headD 0 ≤ v ∧ v ≤ i.2.tail.headD 0

def isAssumesSpec : Contract :=
  .returning
    (fun i => 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ i.2.tail.headD 0 ∧
      i.2.tail.headD 0 ≤ (i.1.arrs "t").length)
    fun i _ γ' => γ' = i.1

def normLineSpec : Contract :=
  .void (fun i => Inv i.1 ∧ i.1.vars "cnt" ≤ i.1.vars "n")
    fun i γ' => Inv γ' ∧ γ'.vars "n" = i.1.vars "n" ∧ γ'.vars "cnt" ≤ i.1.vars "cnt" + 1

def endLineSpec : Contract :=
  .void
    (fun i => Inv i.1 ∧ 0 ≤ i.2.headD 0 ∧ i.2.headD 0 ≤ i.2.tail.headD 0 ∧
      i.2.tail.headD 0 ≤ i.1.vars "n" ∧ i.1.vars "cnt" ≤ i.2.tail.headD 0)
    fun i γ' => Inv γ' ∧ γ'.vars "n" = i.1.vars "n" ∧ γ'.vars "cnt" ≤ i.1.vars "cnt" + 1

def parseAssumesSpec : Contract :=
  .void
    (fun i => i.2.headD 0 = i.1.vars "n" ∧ 0 ≤ i.1.vars "n" ∧ 0 ≤ i.1.vars "K" ∧
      0 ≤ i.1.vars "N" ∧ (i.1.arrs "t").length = (i.1.vars "n").toNat ∧
      (i.1.arrs "tmp").length = (i.1.vars "K").toNat ∧
      (i.1.arrs "out").length = (i.1.vars "N").toNat ∧
      (i.1.arrs "st").length = (i.1.vars "n").toNat + 1 ∧
      (i.1.arrs "en").length = (i.1.vars "n").toNat + 1)
    fun _ γ' => Inv γ'

def specs : List (PName × Contract) :=
  [("parseAssumes", parseAssumesSpec), ("unitAt", unitAtSpec), ("endLine", endLineSpec),
    ("lineStart", lineStartSpec), ("isAssumes", isAssumesSpec), ("normLine", normLineSpec)]

/-! ### The small procedures -/

theorem body_unitAt :
    ProcWp (specContracts prog.table specs) unitAtSpec prog.table "unitAt" := by
  refine ⟨unitAt, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [i, n], _ =>
    obtain ⟨hi, hin, hn⟩ := hpre
    simp only [List.headD_cons, List.tail_cons] at hi hin hn
    simp only [unitAt, unitAtSpec]
    wp_if h
    · have hb : i.toNat < (γ.arrs "t").length := by omega
      wp_steps [hi, hb]
      wp_eval
    · wp_steps
      wp_eval

def LS (γ : GlobalState) (a0 e : Int) (τ : State) : Prop :=
  τ.glob = γ ∧ τ.lv "e" = e ∧ a0 ≤ τ.lv "a" ∧ τ.lv "a" ≤ e

set_option maxHeartbeats 4000000 in
theorem body_lineStart :
    ProcWp (specContracts prog.table specs) lineStartSpec prog.table "lineStart" := by
  refine ⟨lineStart, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [a, e], _ =>
    obtain ⟨ha, hae, he⟩ := hpre
    simp only [List.headD_cons, List.tail_cons] at ha hae he
    simp only [lineStart, lineStartSpec]
    wp_steps
    wp_while LS γ a e
    case init =>
      wp_eval [LS]
      and_intros
      all_goals first | rfl | omega
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hg, hev, ha0, hae'⟩ hgd
      wp_eval at hg hev ha0 hae' hgd
      subst g
      have h0 : 0 ≤ l "a" := by omega
      have hb : (l "a").toNat < (γ.arrs "t").length := by omega
      wp_step [h0, hb]
      simp only [isWs]
      wp_if h
      all_goals
        wp_steps
        wp_eval [LS]
        and_intros
        all_goals first | rfl | omega
    case exit =>
      rintro ⟨g, l⟩ ⟨hg, hev, ha0, hae'⟩ hgd
      wp_eval at hg hev ha0 hae' hgd
      subst g
      wp_steps
      wp_eval
      and_intros
      all_goals first | rfl | omega

set_option maxHeartbeats 4000000 in
theorem body_isAssumes :
    ProcWp (specContracts prog.table specs) isAssumesSpec prog.table "isAssumes" := by
  refine ⟨isAssumes, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [a, e], _ =>
    obtain ⟨ha, hae, he⟩ := hpre
    simp only [List.headD_cons, List.tail_cons] at ha hae he
    simp only [isAssumes, isAssumesSpec, prefixOk, sLetter]
    wp_step
    wp_if h
    · have b1 : 0 ≤ a + 1 := by omega
      have b2 : 0 ≤ a + 2 := by omega
      have b3 : 0 ≤ a + 3 := by omega
      have b4 : 0 ≤ a + 4 := by omega
      have b5 : 0 ≤ a + 5 := by omega
      have b6 : 0 ≤ a + 6 := by omega
      have b7 : 0 ≤ a + 7 := by omega
      have c0 : a.toNat < (γ.arrs "t").length := by omega
      have c1 : (a + 1).toNat < (γ.arrs "t").length := by omega
      have c2 : (a + 2).toNat < (γ.arrs "t").length := by omega
      have c3 : (a + 3).toNat < (γ.arrs "t").length := by omega
      have c4 : (a + 4).toNat < (γ.arrs "t").length := by omega
      have c5 : (a + 5).toNat < (γ.arrs "t").length := by omega
      have c6 : (a + 6).toNat < (γ.arrs "t").length := by omega
      have c7 : (a + 7).toNat < (γ.arrs "t").length := by omega
      wp_step
      wp_step [ha, c0]
      wp_step
      wp_step [b1, c1]
      wp_step
      wp_step [b2, c2]
      wp_step
      wp_step [b3, c3]
      wp_step
      wp_step [b4, c4]
      wp_step
      wp_step [b5, c5]
      wp_step
      wp_step [b6, c6]
      wp_step
      wp_step [b7, c7]
      wp_if h2
      all_goals (wp_steps; wp_eval)
    · wp_steps
      wp_eval

/-! ### `normLine`: the result, when kept, is clean -/

def N1 (γ : GlobalState) (len : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "t" = γ.arrs "t" ∧ τ.arr "out" = γ.arrs "out" ∧
    τ.arr "st" = γ.arrs "st" ∧ τ.arr "en" = γ.arrs "en" ∧
    (τ.arr "tmp").length = (γ.arrs "tmp").length ∧
    τ.lv "len" = len ∧ 0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ τ.lv "i" ∧ τ.lv "i" ≤ len ∧
    (τ.lv "run" = 0 ∨ τ.lv "run" = 1) ∧
    (τ.lv "run" = 1 → 0 < τ.lv "j" ∧ (τ.arr "tmp")[(τ.lv "j" - 1).toNat]?.getD 0 = 32) ∧
    (τ.lv "run" = 0 → τ.lv "j" = 0 ∨ (τ.arr "tmp")[(τ.lv "j" - 1).toNat]?.getD 0 ≠ 32) ∧
    Sp (τ.arr "tmp") (τ.lv "j").toNat

def N2 (γ : GlobalState) (len : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "t" = γ.arrs "t" ∧ τ.arr "out" = γ.arrs "out" ∧
    τ.arr "st" = γ.arrs "st" ∧ τ.arr "en" = γ.arrs "en" ∧
    (τ.arr "tmp").length = (γ.arrs "tmp").length ∧
    0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ len ∧ Sp (τ.arr "tmp") (τ.lv "j").toNat ∧
    0 ≤ τ.lv "a" ∧ τ.lv "a" ≤ τ.lv "j" ∧ (τ.lv "done" = 0 ∨ τ.lv "done" = 1) ∧
    (τ.lv "done" = 1 → τ.lv "a" < τ.lv "j" ∧ ¬ IsWs ((τ.arr "tmp")[(τ.lv "a").toNat]?.getD 0))

def N3 (γ : GlobalState) (len : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "t" = γ.arrs "t" ∧ τ.arr "out" = γ.arrs "out" ∧
    τ.arr "st" = γ.arrs "st" ∧ τ.arr "en" = γ.arrs "en" ∧
    (τ.arr "tmp").length = (γ.arrs "tmp").length ∧
    0 ≤ τ.lv "j" ∧ τ.lv "j" ≤ len ∧ Sp (τ.arr "tmp") (τ.lv "j").toNat ∧
    0 ≤ τ.lv "a" ∧ τ.lv "a" ≤ τ.lv "b" ∧ τ.lv "b" ≤ τ.lv "j" ∧
    (τ.lv "a" < τ.lv "j" → ¬ IsWs ((τ.arr "tmp")[(τ.lv "a").toNat]?.getD 0)) ∧
    (τ.lv "done" = 0 ∨ τ.lv "done" = 1) ∧
    (τ.lv "done" = 1 → τ.lv "a" < τ.lv "b" ∧ ¬ IsWs ((τ.arr "tmp")[(τ.lv "b" - 1).toNat]?.getD 0))

def N4 (γ : GlobalState) (tmp0 : List Int) (a b : Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.arr "t" = γ.arrs "t" ∧ τ.arr "tmp" = tmp0 ∧ τ.arr "en" = γ.arrs "en" ∧
    τ.arr "st" = (γ.arrs "st").set (γ.vars "cnt").toNat (γ.vars "m") ∧
    (τ.arr "out").length = (γ.arrs "out").length ∧
    τ.lv "a" = a ∧ τ.lv "b" = b ∧ 0 ≤ τ.lv "k" ∧ τ.lv "k" ≤ b - a ∧
    (∀ q, q < (γ.vars "m").toNat → (τ.arr "out")[q]?.getD 0 = (γ.arrs "out")[q]?.getD 0) ∧
    (∀ q, q < (τ.lv "k").toNat →
      (τ.arr "out")[(γ.vars "m").toNat + q]?.getD 0 = (τ.arr "tmp")[(τ.lv "a").toNat + q]?.getD 0)

set_option maxHeartbeats 8000000 in
theorem body_normLine :
    ProcWp (specContracts prog.table specs) normLineSpec prog.table "normLine" := by
  refine ⟨normLine, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [], _ =>
    obtain ⟨hinv, hcn⟩ := hpre
    simp only at hinv hcn
    obtain ⟨hn0, hK0, hN0, htn, htmpK, houtN, hstn, henn, hm0, hmN, hc0, hgood⟩ :=
      inv_parts _ hinv
    simp only [normLine, normLineSpec]
    wp_step
    rename_i len
    wp_if hl
    · wp_step
    have hlen0 : 0 ≤ len := by omega
    have hlenK : len ≤ γ.vars "K" := by omega
    wp_steps
    wp_while N1 γ len
    case init =>
      wp_eval [N1]
      and_intros
      all_goals first | rfl | omega | (intro hx; exfalso; omega) | (intro hx; left; omega) | skip
      all_goals (unfold Sp; exact ⟨fun k hk => by omega, fun k hk => by omega⟩)
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hv, ht, hou, hs, he, htmp, hlv, hj0, hji, hil, hrun, hr1, hr0, hsp⟩ hg
      wp_eval at hv ht hou hs he htmp hlv hj0 hji hil hrun hr1 hr0 hsp hg
      have hjlt : (l "j").toNat < (g.arrs "tmp").length := by rw [htmp]; omega
      wp_step
      rename_i c
      simp only [isWs]
      wp_if h
      · try wp_steps
        wp_if hr
        · have hadj : (l "j").toNat = 0 ∨ (g.arrs "tmp")[(l "j").toNat - 1]?.getD 0 ≠ 32 := by
            rcases hr0 (by omega) with h0 | hne
            · left; omega
            · right; rwa [show (l "j").toNat - 1 = (l "j" - 1).toNat by omega]
          wp_steps [hj0, hjlt]
          wp_eval [N1]
          and_intros
          all_goals first | rfl | omega | assumption | (intro hx; exfalso; omega) | skip
          all_goals first
            | (simp [gs _ _ _ _ hjlt]; done)
            | (simp [hjlt]; done)
            | exact sp_push _ _ _ _ hjlt hsp (Or.inl rfl) (fun _ => hadj) (by omega)
        · obtain ⟨hj1, htj⟩ := hr1 (by omega)
          wp_steps
          wp_eval [N1]
          and_intros
          all_goals first | rfl | omega | assumption | (intro hx; exfalso; omega) | skip
      · have hne : ¬ IsWs c := by unfold IsWs; omega
        have hne32 : c ≠ 32 := fun e => hne (e ▸ ws32)
        wp_steps [hj0, hjlt]
        wp_eval [N1]
        and_intros
        all_goals first | rfl | omega | assumption | (intro hx; exfalso; omega) | skip
        all_goals first
          | (simp [gs _ _ _ _ hjlt, hne32]; done)
          | (right; simp [gs _ _ _ _ hjlt]; exact hne32)
          | (simp [hjlt, hne32]; done)
          | exact sp_push _ _ _ _ hjlt hsp (Or.inr hne) (fun e => absurd e hne32) (by omega)
    case exit =>
      rintro ⟨g, l⟩ ⟨hv, ht, hou, hs, he, htmp, hlv, hj0, hji, hil, hrun, hr1, hr0, hsp⟩ hg
      wp_eval at hv ht hou hs he htmp hlv hj0 hji hil hrun hr1 hr0 hsp hg
      wp_steps
      wp_while N2 γ len
      case init =>
        wp_eval [N2]
        and_intros
        all_goals first | rfl | omega | assumption | (intro hx; exfalso; omega) | skip
      case guard => intro τ _; wp_eval
      case body =>
        rintro ⟨g, l⟩ ⟨hv, ht, hou, hs, he, htmp, hj0, hjn, hsp, ha0, haj, hd, hd1⟩ hg
        wp_eval at hv ht hou hs he htmp hj0 hjn hsp ha0 haj hd hd1 hg
        have hb : (l "a").toNat < (g.arrs "tmp").length := by rw [htmp]; omega
        wp_step [ha0, hb]
        simp only [isWs]
        wp_if h
        all_goals
          wp_steps
          wp_eval [N2]
          and_intros
          all_goals first | rfl | omega | assumption | (intro hx; exfalso; omega) | (unfold IsWs; omega) | skip
      case exit =>
        rintro ⟨g, l⟩ ⟨hv, ht, hou, hs, he, htmp, hj0, hjn, hsp, ha0, haj, hd, hd1⟩ hg
        wp_eval at hv ht hou hs he htmp hj0 hjn hsp ha0 haj hd hd1 hg
        wp_steps
        wp_while N3 γ len
        case init =>
          wp_eval [N3]
          and_intros
          all_goals first | rfl | omega | assumption | (intro hx; exfalso; omega) | skip
          all_goals (intro hlt; exact (hd1 (by omega)).2)
        case guard => intro τ _; wp_eval
        case body =>
          rintro ⟨g, l⟩ ⟨hv, ht, hou, hs, he, htmp, hj0, hjn, hsp, ha0, hab, hbj, hfirst, hd, hd1⟩ hg
          wp_eval at hv ht hou hs he htmp hj0 hjn hsp ha0 hab hbj hfirst hd hd1 hg
          have hb0 : 0 ≤ l "b" - 1 := by omega
          have hb : (l "b" - 1).toNat < (g.arrs "tmp").length := by rw [htmp]; omega
          wp_step [hb0, hb]
          simp only [isWs]
          wp_if h
          all_goals
            wp_steps
            wp_eval [N3]
            and_intros
            all_goals first | rfl | omega | assumption | (intro hx; exfalso; omega) | (unfold IsWs; omega) | skip
        case exit =>
          rintro ⟨⟨gv, ga⟩, l⟩ ⟨hv, ht, hou, hs, he, htmp, hj0, hjn, hsp, ha0, hab, hbj, hfirst, hd,
            hd1⟩ hg
          wp_eval at hv ht hou hs he htmp hj0 hjn hsp ha0 hab hbj hfirst hd hd1 hg
          subst hv
          wp_if hba
          · have hdone : l "done" = 1 := by omega
            have hfa : ¬ IsWs ((ga "tmp")[(l "a").toNat]?.getD 0) := hfirst (by omega)
            have hfb : ¬ IsWs ((ga "tmp")[(l "b").toNat - 1]?.getD 0) := by
              rw [show (l "b").toNat - 1 = (l "b" - 1).toNat by omega]; exact (hd1 hdone).2
            wp_if hN
            · wp_step
            have hcl : (γ.vars "cnt").toNat < (ga "st").length := by rw [hs]; omega
            wp_steps [hc0, hcl]
            wp_while N4 γ (ga "tmp") (l "a") (l "b")
            case init =>
              wp_eval [N4]
              and_intros
              all_goals first | rfl | omega | assumption | (rw [hs]; done) | (rw [he]; done) | (rw [ht]; done) | (rw [hou]; done) | (intro q hq; omega) | (intro q _; rw [hou]) | (intro q _; rfl) | skip
            case guard => intro τ _; wp_eval
            case body =>
              rintro ⟨⟨gv4, ga4⟩, l'⟩ ⟨hv4, ht4, htmp4, he4, hs4, hol4, ha4, hb4, hk0, hkb, hagree,
                hcop⟩ hg4
              wp_eval at hv4 ht4 htmp4 he4 hs4 hol4 ha4 hb4 hk0 hkb hagree hcop hg4
              subst hv4
              have hr0 : 0 ≤ l' "a" + l' "k" := by omega
              have hr : (l' "a" + l' "k").toNat < (ga4 "tmp").length := by
                rw [htmp4, htmp]; omega
              have hw0 : 0 ≤ γ.vars "m" + l' "k" := by omega
              have hw : (γ.vars "m" + l' "k").toNat < (ga4 "out").length := by rw [hol4]; omega
              wp_steps [hr0, hr, hw0, hw]
              wp_eval [N4]
              and_intros
              all_goals first | rfl | omega | assumption | (simp [hol4]; done) | skip
              all_goals first
                | (intro q hq
                   rw [if_neg (by omega)]
                   exact hagree q hq)
                | (intro q hq
                   by_cases hqk : q = (l' "k").toNat
                   · rw [if_pos ⟨by omega, hw⟩,
                       show (l' "a" + l' "k").toNat = (l' "a").toNat + q by omega]
                   · rw [if_neg (by omega)]
                     exact hcop q (by omega))
            case exit =>
              rintro ⟨⟨gv4, ga4⟩, l'⟩ ⟨hv4, ht4, htmp4, he4, hs4, hol4, ha4, hb4, hk0, hkb, hagree,
                hcop⟩ hg4
              wp_eval at hv4 ht4 htmp4 he4 hs4 hol4 ha4 hb4 hk0 hkb hagree hcop hg4
              subst hv4
              have hel : (γ.vars "cnt").toNat < (ga4 "en").length := by rw [he4]; omega
              have hcop' : ∀ q, q < (l "b").toNat - (l "a").toNat →
                  (ga4 "out")[(γ.vars "m").toNat + q]?.getD 0 = (ga "tmp")[(l "a").toNat + q]?.getD 0 := by
                intro q hq
                rw [← htmp4, ← ha4]
                exact hcop q (by omega)
              have hclean := clean_of_copy (ga4 "out") (ga "tmp") (l "a").toNat (l "b").toNat
                (l "j").toNat (γ.vars "m").toNat _ (by omega) (by omega) hsp hfa hfb hcop' rfl
              wp_steps [hc0, hel]
              wp_eval
              and_intros
              all_goals first | omega | rfl | skip
              all_goals
                refine inv_mk _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                all_goals (try wp_eval)
                all_goals first
                  | omega
                  | (rw [ht4]; exact htn)
                  | (rw [htmp4, htmp]; exact htmpK)
                  | (rw [hol4]; exact houtN)
                  | (rw [hs4]; simp [hstn]; done)
                  | (simp [he4, henn]; done)
                  | skip
              all_goals
                rw [hs4, he4]
                refine good_ext _ _ _ _ _ _ _ _ hgood (by omega) (by omega) hm0 (by omega) hagree ?_
                  (by omega)
                exact clean_of_copy (ga4 "out") (ga "tmp") (l "a").toNat (l "b").toNat
                  (l "j").toNat (γ.vars "m").toNat _ (by omega) (by omega) hsp hfa hfb hcop' (by omega)
          · wp_steps
            wp_eval
            exact ⟨inv_frame γ _ hinv rfl (congrArg List.length ht) htmp hou hs he, by omega⟩

/-! ### `endLine` and `parseAssumes` -/

set_option maxHeartbeats 4000000 in
theorem body_endLine :
    ProcWp (specContracts prog.table specs) endLineSpec prog.table "endLine" := by
  refine ⟨endLine, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [ls, e], _ =>
    obtain ⟨hinv, hls, hle, hen, hce⟩ := hpre
    simp only [List.headD_cons, List.tail_cons] at hinv hls hle hen hce
    obtain ⟨hn0, -, -, htn, -⟩ := inv_parts _ hinv
    simp only [endLine]
    wp_call
    case pre => wp_eval; omega
    case post =>
      intro a γ₁ ⟨hγ₁, ha1, ha2⟩
      try wp_eval at hγ₁
      try wp_eval at ha1
      try wp_eval at ha2
      subst γ₁
      wp_call
      case pre => wp_eval; omega
      case post =>
        intro r γ₂ hγ₂
        try wp_eval at hγ₂
        subst γ₂
        wp_if hr
        · wp_call
          case pre => exact ⟨hinv, by omega⟩
          case post =>
            intro γ₃ ⟨hinv3, hn3, hc3⟩
            wp_steps
            wp_eval
            exact ⟨hinv3, hn3, hc3⟩
        · wp_steps
          try wp_eval
          refine ⟨hinv, rfl, ?_⟩
          show γ.vars "cnt" ≤ γ.vars "cnt" + 1
          omega

def P (n : Int) (τ : State) : Prop :=
  Inv τ.glob ∧ τ.lv "n" = n ∧ τ.gv "n" = n ∧ 0 ≤ τ.lv "ls" ∧ τ.lv "ls" ≤ τ.lv "i" ∧
    0 ≤ τ.lv "i" ∧ τ.lv "i" ≤ n + 1 ∧ τ.gv "cnt" ≤ τ.lv "i"

set_option maxHeartbeats 4000000 in
theorem body_parseAssumes :
    ProcWp (specContracts prog.table specs) parseAssumesSpec prog.table "parseAssumes" := by
  refine ⟨parseAssumes, rfl, fun ⟨γ, vs⟩ hlen hpre => ?_⟩
  match vs, hlen with
  | [n], _ =>
    obtain ⟨hnv, hn, hK, hN, ht, htmp, hout, hst, hen⟩ := hpre
    simp only [List.headD_cons] at hnv hn hK hN ht htmp hout hst hen
    simp only [parseAssumes]
    wp_steps
    wp_while P n
    case init =>
      wp_eval [P]
      and_intros
      all_goals first | rfl | omega | skip
      all_goals
        refine inv_mk _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals (try wp_eval)
        all_goals first | omega | assumption | exact good_zero _ _ _ _ _ (by omega) | skip
    case guard => intro τ _; wp_eval
    case body =>
      rintro ⟨g, l⟩ ⟨hinv, hnl, hng, hls0, hlsi, hi0, hin, hci⟩ hgd
      wp_eval at hinv hnl hng hls0 hlsi hi0 hin hci hgd
      obtain ⟨-, -, -, htn, -⟩ := inv_parts _ hinv
      wp_call
      case pre => wp_eval; omega
      case post =>
        intro c γ₁ hγ₁
        try wp_eval at hγ₁
        subst γ₁
        wp_if h
        · wp_call
          case pre => wp_eval; exact ⟨hinv, by omega, by omega, by omega, by omega⟩
          case post =>
            intro γ₂ ⟨hinv2, hn2, hc2⟩
            wp_steps
            wp_eval [P]
            and_intros
            all_goals first | rfl | omega | assumption | skip
        · wp_steps
          wp_eval [P]
          and_intros
          all_goals first | rfl | omega | assumption | skip
    case exit =>
      rintro ⟨g, l⟩ ⟨hinv, hnl, hng, hls0, hlsi, hi0, hin, hci⟩ hgd
      wp_eval at hinv hnl hng hls0 hlsi hi0 hin hci hgd
      wp_steps
      try wp_eval
      exact hinv

theorem bodies (p : PName) (s : Contract) (hs : specOf specs p = some s) :
    ProcWp (specContracts prog.table specs) s prog.table p := by
  simp only [specs, specOf] at hs
  split at hs
  · cases hs; subst_vars; exact body_parseAssumes
  · split at hs
    · cases hs; subst_vars; exact body_unitAt
    · split at hs
      · cases hs; subst_vars; exact body_endLine
      · split at hs
        · cases hs; subst_vars; exact body_lineStart
        · split at hs
          · cases hs; subst_vars; exact body_isAssumes
          · split at hs
            · cases hs; subst_vars; exact body_normLine
            · cases hs

/-! ## The theorem -/

theorem parseAssumes_ok : Holds spec prog := by
  refine holds_of_specs (specs := specs) bodies ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have ht := hlen "t"
  have htmp := hlen "tmp"
  have hout := hlen "out"
  have hst := hlen "st"
  have hen := hlen "en"
  simp [prog, findSize, evalExpr, IntBinOp.apply] at ht htmp hout hst hen
  simp only [spec] at hpre
  wp_eval at hpre
  obtain ⟨hn, hK, hN⟩ := hpre
  simp only [main]
  wp_call
  case pre =>
    wp_eval
    have e1 : (gv "n" + 1).toNat = (gv "n").toNat + 1 := by omega
    exact ⟨hn, hK, hN, ht, htmp, hout, hst.trans e1, hen.trans e1⟩
  case post =>
    intro γ₁ hinv
    wp_steps
    simp only [spec]
    wp_eval
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hc0, hg⟩ := inv_parts _ hinv
    exact ⟨hc0, fun j hj => good_parts _ _ _ _ _ hg j hj⟩

end Leadline.ParseAssumes
