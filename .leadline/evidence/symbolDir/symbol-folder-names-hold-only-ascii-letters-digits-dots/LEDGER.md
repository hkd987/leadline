# paths.ts (`symbolDir`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `symbol: string` | global array `t` of its UTF-16 code units, with its length `n`; `pre` keeps every unit in `0..65535` | exact |
| the class `[A-Za-z0-9._-]` | `allowed`: `65..90`, `97..122`, `48..57`, `46`, `95`, `45` | exact |
| code points (the `u` flag) | a high surrogate (`0xD800..0xDBFF`) followed by a low one (`0xDC00..0xDFFF`) is one code point and `i` moves by two; every other unit, lone surrogates included, is one code point | exact |
| `replace(/[^A-Za-z0-9._-]/gu, '_')` | the loop: a unit in the class is copied; any other code point writes one `_` (95). No code point in the class is a pair, so a pair is never kept | exact |
| returned string | array `sd` and the returned length `j` | exact |
| string lengths | unbounded `Int`; `sd` has length `n`, and the result is never longer than the symbol | exact |
| no entry point | harness `main`: `m = symbolDir(t)` into `sd` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `0 ≤ n` | a string has a length |
| `pre`: every `t[k]` in `0..65535` | Assumes: "the symbol is any string": a JavaScript string is any sequence of UTF-16 code units |
| `post`: every `sd[k]`, `k < m`, in `A-Z a-z 0-9 . _ -` | the rule (pattern `bounds`) |
| `post`: `0 ≤ m ≤ n` | the result is a string; each code point becomes at most one unit |
| checks: `"Fees.lateFee(int,int)" ↦ "Fees.lateFee_int_int_"`, a pair `↦ "_"`, lone surrogates `↦ "_"` each, `"aZ09._-"` kept, `"" ↦ ""` | the rule's scenario; the doc comment |

## Frozen

The first hash, `0e90288ca0305f1522dcc7ff44b1a04801ca23994d75c9ca1f988f4b6e6303b5`, was taken
after the encoding, spec and interpreter checks compiled and before the first proof attempt.
`breeze_check.py` then refused a `Decidable` instance for `Allowed` in the frozen region; the
instance was deleted (the checks unfold `Allowed` instead) and the hash below retaken after the
proof attempts began. The encoding and the spec did not change.

frozen: fc59e0077a41bfd9091edfbac66267ef7a9b99985128f9d47a513a7c7b2ca733
