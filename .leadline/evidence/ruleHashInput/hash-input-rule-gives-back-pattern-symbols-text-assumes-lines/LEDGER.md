# gherkin.ts (`ruleHashInput`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `rule: Rule`, of which `ruleHashInput` reads `pattern`, `symbol`, `alsoProves`, `text` and `assumes` | every string, one after the other, in the global array `src` (length `nsrc`), with the offsets `o` (`nal + nas + 4` of them): string `j` is `src[o[j]..o[j + 1])`; 0 is the pattern, 1 the symbol, `2 .. nal + 1` the `nal` strings of `alsoProves`, `nal + 2` the text, `nal + 3 ..` the `nas` Assumes lines | exact: any such strings have this layout; no other field is read |
| `pattern: Pattern`, one of six lowercase words | any code units without 10 | over: `pre` admits every pattern the type admits and more |
| UTF-16 code units (0 to 65535) | any `Int` | exact: the units are only copied |
| the literals `pattern: `, `proves: `, `rule: `, `assumes: `, the `'\n'` of `join` and the `' '` of `join` | the global array `lit`, which `pre` fixes to their units: `"pattern: "`, `"\nproves: "`, `" "`, `"\nrule: "`, `"\nassumes: "` | exact |
| `` `prefix: ${s}` `` (template literal) | `app(1, ...)` copies the prefix from `lit`, then `app(0, ...)` copies `s` from `src`, into the output array `out` | exact: template literals concatenate code units |
| `[symbol, ...alsoProves].join(' ')` | the symbol, then `' '` and the string for each string of `alsoProves` (first loop) | exact: `join` puts the separator between consecutive elements |
| `[l0, l1, l2, ...assumes.map(...)].join('\n')` | each line after the first appended together with the `'\n'` before it (second loop for the Assumes lines) | exact |
| returned string | `out[0..m)`; `out` is declared with length `cap`, and `pre` makes `cap` at least the result's length | exact: `cap` only sizes the buffer the harness writes into |
| string lengths and counts | unbounded `Int` | exact |

Reading the hash input back is not part of the source: it is the harness's, written in Lean as
`decode`. It splits the string at every line break (10), strips `"pattern: "`, `"proves: "` and
`"rule: "` from the first three lines and `"assumes: "` from each further line, and splits the
second line at every space (32). The native-run check's driver reads back the same way in
TypeScript.

## Spec

| conjunct | source |
|---|---|
| `pre`: `nsrc`, `nal`, `nas` ≥ 0; the offsets are in order and within `src` | string layout |
| `pre`: `lit` holds the literals | the source's string literals |
| `pre`: `cap ≥ 25 + (total length of the strings) + nal + 10 * nas` | the output buffer, harness |
| `pre`: the text and each Assumes line hold no 10 | Assumes: "the rule text and the Assumes lines hold no line break" |
| `pre`: the pattern holds no 10 | `Pattern`: every pattern is a lowercase word |
| `pre`: the symbol and each string of `alsoProves` hold no 10 and no 32 | Assumes: "each symbol is non-empty and holds no white space" (asks less: a symbol may be empty and may hold white space other than these two) |
| `post`: `decode(out[0..m))` is the pattern, `[symbol, ...alsoProves]`, the text and the Assumes lines the call started from | rule: "The hash input of a rule gives back its pattern, symbols, text and Assumes lines" (pattern `round-trip`) |
| checks: the unit test's rule gives "pattern: bounds\nproves: calculateFee\nrule: Fee is never negative and never exceeds the cap\nassumes: balance is zero or greater", which reads back; rewording the text changes the hash input; two symbols and two Assumes lines; empty strings and no Assumes line; `post` accepts the unit test's result and rejects one with a symbol changed | the unit test in `packages/core/src/gherkin.test.ts`, the rule's scenario, boundary cases |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, the specification and the interpreter
checks compiled, and before the first proof attempt:

frozen: 5bae98be79409e813f8b81a1d9dae92ce5cd4ce0cb9e9d3395f0439f8c87dab2

Refrozen twice, after the proof was written, to get past `breeze_check.py`, with the claim
unchanged:

1. The checker refuses an `instance` in the frozen region, and the specification declared one to
   make `NoUnit` decidable for the checks. `NoUnit` became an `abbrev` of the same proposition
   and the `instance` was removed.

   frozen: 7db85957360de1eee944fde16b71e1b2cea2c2c34cc1e218888a42ab99bfaa69

2. The checker's audit refuses the auxiliary case analysis Lean registers for a `match` with a
   catch-all branch (`Lean.sparseCasesOnExt`), which `strip`, `stripAll` and `decode` used.
   They were rewritten with `Option.bind`, `head?` and `tail`; each returns the same value for
   every input.

frozen: 8016c1007ff586ded9beb4ac8437a13a2e64aed191e74dc323ebabac1f5f40bb
