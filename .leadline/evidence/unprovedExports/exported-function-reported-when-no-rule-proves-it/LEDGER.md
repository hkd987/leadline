# lint.ts (`unprovedExports`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `scope: Scope` (`'tagged' \| 'exported'`) | argument `scope`, 0 or 1 | exact |
| `mode: Mode` | not encoded: it sets only each problem's `severity`, which the rule does not concern | exact (the output is read only for which functions are reported) |
| `functions: readonly DomainFunction[]` | global arrays of length `n`: `ids[k]`, `exp[k]` | exact |
| `f.id`, a string compared only through `proved.has` | one integer per distinct string | exact: equality is all that is used |
| `f.exported: boolean` | `exp[k]`, 1 true, 0 false | exact |
| `f.file`, `f.line` | not encoded: they go only into the problem's location | exact (the output is read only for which functions are reported) |
| `proved: ReadonlySet<string>` | global array `pr[0..m)` of ids | exact: a set is read only by `has` |
| `proved.has(f.id)` | procedure `has`: a scan of `pr` for the id, 1 if found | exact |
| `f.exported && !proved.has(f.id)` | `WHEN exp[k] == 1 (… CALL "has" … WHEN h == 0 …)`, short-circuit kept | exact |
| `if (scope === 'tagged') return []` | `WHEN scope == 0 (RETURN 0)`: the empty list, length 0 | exact |
| `functions.filter(…).map(…)`: one problem per kept function, in order | append `k` to the global array `out` for each kept function; return the count | exact: a problem is determined by its function and `mode` |
| the returned problem's `severity`, `code`, `message`, `location` | the index `k` of its function | exact (projection: the rule reads only which functions are reported) |
| no entry point | harness `main`: `cnt = unprovedExports(scope)` from the globals | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `n, m ≥ 0` | array lengths |
| `pre`: `scope` is 0 or 1; each `exp[k]` is 0 or 1 | the `Scope` type and `exported: boolean` |
| ids and proved ids unconstrained | Assumes: "function ids are compared as opaque strings" |
| `post`: `cnt ≥ 0`, each reported index in `[0, n)` | the returned list names domain functions |
| `post`: `out[0..cnt)` strictly increasing | each function reported at most once, in the order of `functions` (doc comment: "each exported function … that no rule proves") |
| `post`: function `k` is reported iff `scope = 1`, `exp[k] = 1` and no `pr[j]` equals `ids[k]` | rule: "An exported domain function is reported exactly when the scope is exported and no rule proves it" |
| checks: the scenario under `exported` gives `[1]`, under `tagged` gives `[]`; duplicate ids; a proved id with no function; no functions | the rule's scenario and one case per other path |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, spec and interpreter checks compiled
and before the first proof attempt:

frozen: 5843f0f597edfe4b4d7235f0c0b6e58103be9c76f28fa19f828a22d0ed9582ba
