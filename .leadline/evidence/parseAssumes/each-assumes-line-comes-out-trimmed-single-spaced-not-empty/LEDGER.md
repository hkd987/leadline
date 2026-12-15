# text.ts (`parseAssumes`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `description: string` | global array `t` of its UTF-16 code units, with its length `n` | exact |
| `split(/\r?\n/u)` | `parseAssumes` scans `t` with `i` from 0 to `n`; `unitAt` reads `t[i]`, and 10 at `i = n`; each 10 (line feed) ends the line `t[ls..i)` | exact: the pieces of the split are the runs between line feeds, in order; a carriage return before a line feed stays in the line, where the split drops it, and `trim()` removes it (13 is white space), so nothing below reads a different line |
| `.map((line) => line.trim())` | `lineStart`: the first unit of the line that is not white space (`isWs`), `a`; the end of the trimmed line is never read | exact: the prefix test and the result below depend only on the line from `a` |
| `\s` and `trim()` | `isWs`: 9–13, 32, 160, 5760, 8192–8202, 8232, 8233, 8239, 8287, 12288, 65279 | exact: the WhiteSpace and LineTerminator sets of ECMA-262 with the `u` flag (checked against Node over every code unit) |
| `.filter((line) => ASSUMES.test(line))`, `ASSUMES = /^assumes:\s*/iu` | `isAssumes`: when the line has at least 8 units from `a`, the units `a`…`a + 7` are `a`/`A`, `s`/`S`/`ſ`, `s`/`S`/`ſ`, `u`/`U`, `m`/`M`, `e`/`E`, `s`/`S`/`ſ`, `:` | exact: `\s*` matches the empty string; the case-insensitive sets are those Node matches over every code point; `:` is not white space, so the test on the trimmed line is this test from `a` |
| `normalizeRuleText(line.replace(ASSUMES, ''))`: `normalize('NFC')` of the text after the prefix | not encoded: `normLine` takes any string, a `HAVOC` length `len` and a `HAVOC` unit per position, whatever the line was | over: whatever the prefix removal and NFC return is among the strings `normLine` takes |
| `.replace(WHITESPACE, ' ')`, `WHITESPACE = /\s+/gu` | `normLine`'s first loop copies into `tmp`, writing one 32 for the first unit of each maximal run of white space | exact |
| `.trim()` | `normLine`'s next two loops skip white space at the front and back of `tmp[0..j)`, giving `tmp[a..b)` | exact |
| `.filter((line) => line.length > 0)` | only `tmp[a..b)` with `b > a` is kept: copied to `out[m..m + b - a)`, with `st[cnt] = m`, `en[cnt] = m + b - a`, and `cnt` incremented | exact |
| the result array | `cnt` strings, the `j`-th being `out[st[j]..en[j])`; `st` and `en` have `n + 1` places (a description of `n` units has at most `n + 1` lines) | exact |
| the sizes of `tmp` (`K`) and `out` (`N`) | `normLine` stops the run (`STOP`) when the string it takes is longer than `K`, or when the output would pass `N` units | exact: `pre` admits every `K ≥ 0` and `N ≥ 0`, and with both at least the description's results' total length no run is stopped |
| string lengths | unbounded `Int` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `n ≥ 0`; the code units are any integers; `K ≥ 0`, `N ≥ 0` | Assumes: "the rule description is any string" (and more: any integers); `K` and `N` are sizes, any size |
| `post`: `0 ≤ cnt`, and for each `j < cnt`, `0 ≤ st[j] < en[j]` | rule: "not empty" |
| `post`: `Clean out st[j] en[j]`: the first and last units of the result are not white space | rule: "trimmed" |
| `post`: `Clean`: every white space unit in the result is 32, and no two 32s touch | rule: "single-spaced" |
| checks: the scenario's description gives `capCents is zero or greater` and `the balance is whole`; `ſ` in the prefix, CRLF, a prefix without its colon, white space only after the prefix, a tab and a line feed inside an NFC result, the empty description; `post` accepts two clean results and rejects a double space and an empty result | the rule's scenario, and one case per branch |

## Frozen

Taken with `breeze-freeze Verify.lean` after the interpreter checks and the native-run check
compiled, and before the first proof attempt:

frozen: 10d30b7425ca15e3451b75b24b2a1f243234167e912e5e931df599890654ad9b
