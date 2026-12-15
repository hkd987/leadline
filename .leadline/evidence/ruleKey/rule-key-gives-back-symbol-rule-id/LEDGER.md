# gherkin.ts (`ruleKey`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `rule: { symbol, ruleId }` | the two strings, each a global array of its UTF-16 code units with its length: `s` (`ns`), `r` (`nr`); `ruleKey` reads no other field | exact |
| UTF-16 code units (0 to 65535) | any `Int`; `pre` restricts only the rule id's units, so every pair of strings is among the inputs | exact: the units are only copied |
| `` `${rule.symbol}#${rule.ruleId}` `` | the first loop copies `s` to `k[0..ns)`, then 35 (`#`) goes to `k[ns]`, the second loop copies `r` to `k[ns + 1 ..)`; the procedure returns `ns + 1 + nr` | exact: template literals concatenate code units |
| returned string | the array `k`, declared with length `ns + 1 + nr`, and the global `nk` the harness stores the length in | exact |
| string lengths | unbounded `Int` | exact |

The split back into the parts is not part of the source: it is the harness's, written in Lean as
`splitKey` (the units before and after the last 35, as `key.slice(0, p)` and `key.slice(p + 1)`
with `p = key.lastIndexOf('#')`). The native-run check's driver splits the same way in
TypeScript.

## Spec

| conjunct | source |
|---|---|
| `pre`: `ns ≥ 0`, `nr ≥ 0` | string lengths |
| `pre`: no code unit of the rule id is 35 | Assumes: "the rule id holds no "#"" |
| `post`: `splitKey(k[0..nk))` is the symbol and the rule id the call started from | rule: "A rule key gives back its symbol and rule id" (pattern `round-trip`) |
| checks: "Fees.lateFee(int)" and "late-fee-never-decreases" give "Fees.lateFee(int)#late-fee-never-decreases", which splits back; a symbol holding `#` comes back; empty parts give "#"; a rule id holding `#` is outside `pre` and does not come back | the rule's scenario, the unit test `ruleKey({ symbol: 'f', ruleId: 'r' })` is `'f#r'`, and boundary cases |

The symbol may hold `#` (the split is at the last one), so `pre` asks nothing of it.

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, the specification and the interpreter
checks compiled, and before the first proof attempt:

frozen: 9836ae9e121710d1ac1d38bb6198436c0e6efd869597af54d1f029ba979ab4c5
