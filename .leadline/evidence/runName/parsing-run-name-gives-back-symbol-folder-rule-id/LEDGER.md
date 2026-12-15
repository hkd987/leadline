# paths.ts (`runName`, `parseRunName`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `symbol: string` | global array `t` of its UTF-16 code units, with its length `n`; `pre` keeps every unit in `0..65535` | exact |
| `ruleId: string` | global array `r` of its code units, with its length `nr` | exact |
| `symbolDir(symbol)` | the procedure `symbolDir`, encoded as in the run for its own rule, writing `sd` and returning its length `s`; its contract is proved here | exact |
| `runName`: `${symbolDir(symbol)}--${ruleId}` | `nm`: `sd[0..s)` copied, then 45, 45, then `r[0..nr)` copied; its length `L = s + 2 + nr` | exact |
| `name.lastIndexOf('--')` | a loop from `i = L - 2` down to `0` that stops at the first `i` with `nm[i] = nm[i + 1] = 45`; `at = -1` when there is none (also when `L < 2`) | exact |
| `at <= 0 \|\| at + 2 >= name.length` gives `undefined` | `ok = 0` | exact |
| `name.slice(0, at)`, `name.slice(at + 2)` | the ranges `nm[0..at)` and `nm[at + 2..L)`, not copied: the encoding returns their bounds `pos = at` and `len = L` | exact |
| `{ symbolDir, ruleId }` | `ok = 1` with those two ranges | exact |
| string lengths | unbounded `Int`; `nm` has length `n + nr + 2`, room for any run name | exact |
| no entry point | harness `main`: the run name of `t` and `r`, then its parse; `m = s` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `1 ≤ n`, every `t[k]` in `0..65535` | Assumes: "the symbol is not empty"; the symbol is a string |
| `pre`: `RuleId r nr`, i.e. `^[a-z0-9]+(-[a-z0-9]+)*$` | Assumes: "the rule id is lowercase ASCII words joined by single hyphens"; `isRuleId` |
| `post`: `ok = 1` | the parse does not give `undefined` |
| `post`: `pos = m` and `nm[0..pos) = sd[0..m)` | rule: "gives back its symbol folder" |
| `post`: `len = pos + 2 + nr` and `nm[pos + 2..len) = r[0..nr)` | rule: "gives back its rule id" |
| checks: the scenario; `("a-", "x")`; outside `pre`, `("", "x")` does not parse and `("a", "x--y")` splits as `("a--x", "y")` | the rule's scenario; the doc comments |

## Frozen

The hash was taken after the encoding, spec and interpreter checks compiled and before the
first proof attempt.

frozen: 2d7234b942c711efaccb3dc973f74bb5c8ee239392b5dc4e71468025c86e9e78
