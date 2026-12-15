# text.ts (`slugify`, `isRuleId`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `text: string` | global array `t` of its UTF-16 code units, with its length `n` | exact |
| `text.normalize('NFKD').replace(/\p{M}/gu, '').toLowerCase()` | not encoded: `t` stands for the code units that chain returns, and `pre` admits any code units, so whatever NFKD, the mark removal and `toLowerCase` return is among the inputs | over |
| `split(/[^a-z0-9]+/u)` then `filter((w) => w.length > 0)` | two scans of `t` with `i` from 0 to `n`; `unitAt` reads `t[i]`, and 0 at `i = n`; a word is a maximal run `t[s..i)` of units in `[a-z0-9]` (48–57, 97–122) | exact: the non-empty pieces of the split are those runs, in order; no surrogate is in `[a-z0-9]`, so code units and code points give the same runs |
| `STOP_WORDS.has(w)` | `isStop`: the word's length and first three units against the twelve entries `a`, `an`, `and`, `are`, `be`, `is`, `it`, `its`, `of`, `or`, `the`, `to` | exact |
| `kept`, `chosen = kept.length > 0 ? kept : words` | the first scan counts the words that are not stop words (`nk`); the second visits a word when `nk = 0` or it is not a stop word | exact |
| the `for` loop, `next`, `break` | `append`: `next` is the word's length when the slug is empty, else `m + 1 + len`; it returns 1 (the second scan stops) when `next > 64`, else writes 45 (`-`) when `m > 0` and calls `copy` | exact |
| `slug` | global array `o` of 64 units and its length `m`; every write is in bounds (the proof shows it, or the encoding would fault) | exact |
| `slug.length > 0 ? slug : 'rule'` | when `m = 0`, `o[0..4)` becomes 114, 117, 108, 101 and `m = 4` | exact |
| `/^[a-z0-9]+(-[a-z0-9]+)*$/u.test(id)` | `isRuleId`: an automaton over `o[0..m)`; `st` is 1 after a letter or digit, 0 at the start and after a hyphen; a hyphen with `st = 0`, or any other unit, returns 0; the match needs `st = 1` at the end | exact: the pattern without the `m` flag anchors at both ends of the string; no surrogate is in `[a-z0-9-]` |
| `&& id.length <= MAX_SLUG_LENGTH` | `m <= 64` checked after the automaton | exact |
| booleans | 1 for `true`, 0 for `false` | exact |
| string lengths | unbounded `Int` | exact |
| `isRuleId(slugify(text))` | harness `main`: `slugify` on `t`, then `isRuleId` on `o[0..m)`, its answer in `ok` | exact |

`isRuleId` runs in the harness only on slugs, so the native-run check never sees it reject. Its
encoding is also checked on its own in `Verify.lean` (interpreter checks): it accepts
`fee-never-negative` and 64 letters, and rejects a leading, trailing or doubled hyphen, a capital,
the empty string and 65 letters.

## Spec

| conjunct | source |
|---|---|
| `pre`: `n ≥ 0`; the code units are any integers | Assumes: "the text is any Unicode string" (and more: any integers, and any result of the Unicode steps) |
| `post`: `RuleId o m`: `0 < m ≤ 64`, every unit of `o[0..m)` is in `[a-z0-9]` or is `-`, the first and last are in `[a-z0-9]`, and no two hyphens touch | rule: "Every slug is a valid rule id": the slug matches `^[a-z0-9]+(-[a-z0-9]+)*$` and has at most 64 units (`isRuleId`'s doc comment and `MAX_SLUG_LENGTH`) |
| `post`: `ok = 1` | rule: `isRuleId` returns true on the slug |
| checks: the scenario's text (lower-cased) gives `fee-never-negative-never-exceeds-cap`; U+2014 and the empty string give `rule`; stop words only are kept; the 64-unit limit keeps `a`×61`-bb` and stops at the first word that does not fit; `post` rejects a doubled hyphen and a 65-unit slug | the rule's two scenarios, and one case per branch |

## Frozen

Taken with `breeze-freeze Verify.lean` after the interpreter checks and the native-run check
compiled, and before the first proof attempt:

frozen: 29ca46229a564fe60a6d8faca79f13b106e9a3d8a42ff313569108a164e654e9
