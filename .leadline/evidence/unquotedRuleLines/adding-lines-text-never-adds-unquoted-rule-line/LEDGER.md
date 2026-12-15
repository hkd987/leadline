# text.ts (`unquotedRuleLines`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `text` and `text + '\n' + more` | global array `u` of the longer text's UTF-16 code units, length `nu`; the shorter text is `u[0..n)`, and `pre` asks `n < nu` and `u[n] = 10` | exact: Assumes "the added lines follow a line break" |
| `` `Rule: ${rule.text}` ``, `` `Assumes: ${a}` `` | `nc ≥ 1` candidates: candidate 0 of kind `Rule`, the others of kind `Assumes`, the text of candidate `c` being `cp[co[c]..co[c] + cl[c])` | exact |
| `text.split(/\r?\n/u)` | a line ends at each line feed and at the end of the text read; `unitAt` reads `u[i]`, and 10 at `i = len` | exact: the pieces of the split are the lines between line feeds |
| `normalizeRuleText(raw)`, `QUOTED_LINE.exec(line)` and the entry `` `${'Assumes' or 'Rule'}: ${line.slice(prefix[0].length)}` `` | not encoded: the entry of the line that ends at `e` is read from `qk[e]` (1 `Rule`, 0 `Assumes`, anything else no entry) and `qp[qo[e]..qo[e] + ql[e])`, any values | over: whatever the normalization, the prefix match and the slice give each line is among the values |
| one entry per line end, the same in both calls | the two calls read the same `qk`, `qo`, `ql` and `qp` | exact: a line of the shorter text that ends at `e < n` is the same string in the longer text; the shorter text's last line, `u[s..n)`, ends at the line feed `u[n]` in the longer one, where `split` drops a carriage return before it, and `normalizeRuleText(x + '\r')` is `normalizeRuleText(x)`: NFC leaves a final carriage return in place (Assumes), and the collapse and the trim remove it |
| `new Set(...)`, `quoted.has(line)` | `isQuoted(c, len)` scans the lines of `u[0..len)` and returns 1 when one line's entry has candidate `c`'s kind and text (`matchAt` compares lengths and units) | exact: `Rule: x` and `Assumes: y` differ in their first unit, so equal strings have equal kinds and equal texts |
| `.filter((line) => !quoted.has(line))` | harness `both`: for each candidate, `r1[c] = 1` when it is unquoted in the shorter text, `r2[c] = 1` in the longer | exact: the two results are these filters of the same candidates, in order |
| string lengths | unbounded `Int` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `0 ≤ n < nu`, `u[n] = 10` | Assumes: "the added lines follow a line break" |
| `pre`: `nc ≥ 1`; any units in `u`, `cp` and the entries; every entry and candidate text lies in its pool | Assumes: "the text, the rule text and the Assumes lines are any strings" (and more: any entry for each line) |
| (ledger only) the two calls share the entry of the line ending at `n` | Assumes: "String.prototype.normalize follows Unicode NFC, which leaves a carriage return ending a line in place" |
| `post`: for every candidate `c`, `r2[c] = 1 → r1[c] = 1` | rule: "Adding lines to a text never adds an unquoted rule line" |
| checks: the scenario's two steps (`Assumes: the cap is set` unquoted, then nothing); an entry of the other kind, an entry whose text differs, a line with no entry, the empty text; `post` accepts the scenario's flags and rejects a candidate only the longer text leaves unquoted | the rule's scenario, and one case per branch |

## Frozen

Taken with `breeze-freeze Verify.lean` after the interpreter checks and the native-run check
compiled, and before the first proof attempt:

frozen: 320615eaac7de131850af2a8cf1a69942c6407324754b3b2f736d2a37aea09a0
