# state.ts (`staleReasons`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `entry: Entry`, of which only `entry.sourceHash` and `entry.ruleHash` are read | the two hashes, parameters `es` and `er` | exact: no other field is read |
| `current: Hashes` (`sourceHash`, `ruleHash`) | parameters `cs` and `cr` | exact |
| hashes are strings compared with `===` | integers compared with `==`, equal integers for equal strings | exact under the Assumes line ("hashes are compared as opaque strings"): only equality is asked |
| the two reason strings | 1 for 'the function or a function it calls changed', 2 for 'the rule or its Assumes: lines changed' | exact: callers only print them |
| the returned array, built as `[...(a ? [] : [s₁]), ...(b ? [] : [s₂])]` | the reasons written in the same order into the global array `r` (capacity 2), and their number `n` returned; the result is `r[0..n)` | exact: the array never holds more than two reasons |
| no entry point | harness `main`: `n = staleReasons(es, er, cs, cr)`, the reasons in `r` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: none | Assumes: "hashes are compared as opaque strings" (any four hashes) |
| `post`: `n` is the number of hashes that changed (`changed`) | rule: "Stale evidence gets one reason for each hash that changed" (pattern `conservation`: reasons in, changed hashes out, counted alike); the scenario, "the evidence has 2 stale reasons" |
| `post`: `r[0..n)` is 1 if the source hash changed, then 2 if the rule hash changed (`owed`) | rule: each changed hash gets its own reason, and an unchanged one none; the reason order of the source |
| checks: both changed `↦ (2, [1, 2])`, none `↦ 0`, one of each `↦ 1`; `post` rejects a missing, an extra and a swapped reason | the rule's scenario, and one plausible wrong output per conjunct |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, the spec, the interpreter checks and the
native-run check compiled, and before the first proof attempt:

frozen: 974ed521606fab8a2a12b1baf21e5758864c2ea2dfeb99e6c136724ba51d2d00
