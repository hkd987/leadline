# text.ts (`normalizeRuleText`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `text: string` | global array `t` of its UTF-16 code units, with its length `n` | exact |
| `text.normalize('NFC')` in the first call | not encoded: `t` stands for the NFC form of the text, and `pre` admits any code units, so every NFC string is among the inputs | over |
| `normalize('NFC')` in the second call, on the first call's result | not encoded: the identity | divergent; argument below |
| `\s` in `/\s+/gu`, and what `trim()` removes | `isWs`: TAB, LF, VT, FF, CR, SPACE, U+00A0, U+1680, U+2000–U+200A, U+2028, U+2029, U+202F, U+205F, U+3000, U+FEFF (ECMA-262 WhiteSpace and LineTerminator; the same set for both) | exact; the native-run check covers every member and the near misses U+0008, U+000E, U+001C, U+001F, U+0021, U+0085, U+180E, U+200B–U+200D, U+2060, U+3001, U+FEFE, U+FF00 |
| code points (the `u` flag) | code units: every white-space character is one BMP unit, and no surrogate, paired or lone, is white space, so runs of white space are the same in units and in code points | exact |
| `replace(WHITESPACE, ' ')` | first loop: copy into `tmp`, writing one 32 for the first unit of each maximal white-space run and nothing for the rest | exact |
| `trim()` | second and third loops skip white space at the front and back of `tmp[0..j)`; the fourth copies `tmp[a..b)` to the output | exact |
| returned string | output array and the returned length `b - a` | exact |
| string lengths | unbounded `Int`; every array has length `n`, and no result is longer than its input | exact |
| `normalizeRuleText(normalizeRuleText(x)) === normalizeRuleText(x)` | harness `main`: `m1 = normA(t)` into `u`, `m2 = normB(u)` into `w`; `normA` and `normB` are the same body | exact |

### Argument for the divergent row

The second call's input `u` is already in NFC, so `u.normalize('NFC')` returns `u` and the
identity is exact on every input the harness gives it.

1. Let `x` be `text.normalize('NFC')`. It is in NFC (normalization is idempotent, UAX #15), so it
   contains neither U+2000 nor U+2001: their canonical decompositions are the singletons U+2002
   and U+2003, which NFC never recomposes.
2. Every other white-space character `w` is a starter with no canonical decomposition, and it
   is in no canonical composition, so NFC neither reorders across it nor composes it with a
   neighbour: `NFC(a + w + b) = NFC(a) + w + NFC(b)`. No other character canonically
   decomposes to white space, so NFC of a string without white space has none either.
3. Write `x = s0 r1 s1 … rk sk` with `ri` its maximal white-space runs. By (2),
   `x = NFC(x) = NFC(s0) r1 NFC(s1) … rk NFC(sk)`, and as the `NFC(si)` hold no white space the
   runs line up, so each `si` is in NFC.
4. The first call returns `u`: the nonempty `si` joined by single U+0020 (a white-space
   character other than U+2000 and U+2001). By (2), `NFC(u)` is the `NFC(si)` joined by U+0020,
   which is `u`.

Evidence for (1) and (2): `difftest/nfc-inert.ts`, run by Node 22 (Unicode 17.0), checks every
code point: for each white-space unit `w` of (2), `NFD(w) = w`, `NFC(p + w) = NFC(p) + w` and
`NFC(w + p) = w + NFC(p)` for every code point `p`; NFC maps U+2000 and U+2001 to other
characters; no other code point's NFD contains white space. It prints
`unicode 17.0: all white space inert under NFC`. The native-run check then compares the
unchanged function, which does call `normalize('NFC')` twice, with the encoding on 125 NFC
inputs, accents, combining marks and an emoji among them: all agree.

## Spec

| conjunct | source |
|---|---|
| `pre`: `n ≥ 0`; the code units are any integers | Assumes: "the text is any Unicode string" (and more) |
| `post`: `m2 = m1`, `m1 ≥ 0`, and `w[k] = u[k]` for every `k < m1` | rule: "Normalizing normalized rule text changes nothing" (pattern `idempotent`): the second result equals the first |
| NFC not encoded (rows above) | Assumes: "String.prototype.normalize follows Unicode NFC, which leaves normalized text unchanged" |
| checks: the scenario's text gives "The fee is never negative" twice; tabs, no-break and ideographic spaces and U+FEFF collapse; white space only and the empty string give the empty string; `post` rejects a second result that changes a unit | the rule's scenario "spacing collapses once" and one case per white-space kind |

## Frozen

Taken with `breeze-freeze Verify.lean` after the interpreter checks and the native-run check
compiled, and before the first proof attempt:

frozen: 3e6e927db19b548b431cfb3c73c79868a40afeffb1fce40c495e37247a65f6a2
