# paths.ts (`evidencePath`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `symbol: string` | global array `t` of its UTF-16 code units, with its length `n`; `pre` keeps every unit in `0..65535` | exact |
| `ruleId: string` | global array `r` of its code units, with its length `nr` | exact |
| `symbolDir(symbol)` | the procedure `symbolDir`, encoded as in the run for its own rule (code points under the `u` flag, the class `[A-Za-z0-9._-]`, one `_` per other code point), writing `sd` and returning its length `s`; its contract is proved here | exact |
| `EVIDENCE_DIR` and the `/` after it | 19 stores of the units of `.leadline/evidence/` into `p[0..19)` | exact |
| the template literal | `sd[0..s)` copied to `p[19..19+s)`, `/` (47) at `p[19+s]`, `r[0..nr)` copied to `p[20+s..)` | exact |
| returned string | array `p` and its length `m = 20 + s + nr` | exact |
| string lengths | unbounded `Int`; `p` has length `n + nr + 20`, room for any path | exact |
| no entry point | harness `main`: the body of `evidencePath` on the globals | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `0 ≤ n`, every `t[k]` in `0..65535` | the symbol is a string |
| `pre`: not (`n = 2` and `t = ..`) | Assumes: "the symbol is not `..`" |
| `pre`: `RuleId r nr`, i.e. `^[a-z0-9]+(-[a-z0-9]+)*$` | Assumes: "the rule id is lowercase ASCII words joined by single hyphens"; `isRuleId` |
| `post`: `p[0..19)` is `.leadline/evidence/` | rule: "lie in the evidence folder" |
| `post`: `ms = m - 20 - nr ≥ 0`; `p[19..19+ms)` in `[A-Za-z0-9._-]` and not `..`; `p[19+ms]` is `/` | rule: the folder segment holds no `/` and does not climb out of the evidence folder |
| `post`: `p[20+ms+k] = r[k]` for `k < nr`, none of them `/` or `.` | rule: "end with the rule id"; the last segment holds no `/` and is not `.` or `..` |
| checks: `("calculateFee", "fee-never-negative-never-exceeds-cap")`, `("a(b", "x-1")`, `("", "r")`; `post` rejects `.leadline/evidence/../x` and `.leadline/evidence/a/x/y` | the rule's scenario; the doc comments |

## Frozen

The hash was taken after the encoding, spec and interpreter checks compiled and before the
first proof attempt.

frozen: 6f56418235287b3ea9072a4efd1092b844d84cbb0d49ea782e8328495e096be7
