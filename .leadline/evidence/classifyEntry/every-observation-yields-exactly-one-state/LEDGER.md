# state.ts (`classifyEntry`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `observation.kind` (`'rule' \| 'orphan'`) | argument `kind`, 0 or 1 | exact |
| `current: Hashes \| undefined` | presence flag `hasCurrent` and the two hashes `curSrc`, `curRule` | exact |
| `entry: Entry \| undefined` | presence flag `hasEntry` and the three fields read: `entSrc`, `entRule`, `result` | exact |
| hash strings, compared with `!==` | one integer per distinct string | exact: equality is all that is used |
| `recheck` (`'passed' \| 'failed' \| 'not-run'`) | 0, 1, 2 | exact |
| returned `State` | its position in `STATES`, `0..7` | exact |
| `entry.result` returned as a `State` | the code of the same string: `proved` 0, `refuted` 3, `inconclusive` 4 | exact |
| fields an orphan lacks | arguments never read on that path | exact |
| `if (…) return …` sequence | `WHEN … RETURN` sequence | exact |
| no entry point | harness `main`: `st = classifyEntry(…)` from nine global inputs | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `kind`, the flags, `recheck` and `result` take only the values their types allow | the `Observation`, `Recheck` and `ProofResult` types; Assumes: "an observation is a rule with optional current hashes, optional evidence and a re-check result, or orphaned evidence" |
| hashes unconstrained | Assumes: "hashes are compared as opaque strings" |
| `post`: the call returns, without fault, a value `0 ≤ st ≤ 7` | rule: "Every observation yields exactly one state" (pattern `total`) |
| checks: missing 2, stale 1, recheck-failed 5, orphaned 6, unresolved 7, refuted 3 | the rule's three scenarios and one case per other branch |

## Frozen

Taken with `breeze-freeze Verify.lean` after the interpreter checks compiled and before the first
proof attempt:

frozen: ca6116b068bfed751169e20f9f1c76cb463eddd8b302914dd586231c92d7f8d5
