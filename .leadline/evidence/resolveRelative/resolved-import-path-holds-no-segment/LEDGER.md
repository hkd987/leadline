# lint.ts (`resolveRelative`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `fromFile: string`, read only through `split('/')` | global array `f` of its `nf ≥ 1` segments | exact: a string and its `/`-separated segments determine each other |
| `specifier: string`, read only through `split('/')` | global array `s` of its `ns ≥ 1` segments | exact |
| a segment, compared only with `'..'`, `'.'` and `''` | an integer: `''` 0, `'.'` 1, `'..'` 2, every other string another integer, distinct strings distinct integers | exact: equality with those three is all that is used |
| `parts`, a growing array | global array `parts` of capacity `nf + ns` and its length `p` | exact: the list never exceeds `nf - 1 + ns` entries, so the capacity is never reached |
| `split('/').slice(0, -1)` | a loop copying `f[0..nf-1)` into `parts` | exact |
| `for (const part of specifier.split('/'))` | a loop over `s[0..ns)` | exact |
| `parts.pop()` | `WHEN p > 0 (p := p - 1)`: on an empty array `pop` does nothing | exact |
| `parts.push(part)` | `parts[p] := x; p := p + 1` | exact |
| `parts.join('/')` | the procedure returns `p`; the result is `parts[0..p)` joined by `/` | exact: no part holds a `/`, so the result's segments are `parts[0..p)`, or the one segment `''` when `p = 0` |
| no entry point | harness `main`: `len = resolveRelative()` from the globals | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `nf ≥ 1`, `ns ≥ 1` | `split` returns at least one segment |
| `pre`: no `f[k]` is 1 or 2 | Assumes: "the importing file's path holds no . or .. segment" |
| specifier's segments unconstrained | Assumes: "the specifier is any string" |
| `post`: the call returns without fault and `len ≥ 0` | pattern `bounds`: the function stays within its arrays |
| `post`: no `parts[q]`, `q < len`, is 1 or 2 | rule: "A resolved import path holds no . or .. segment" (the empty path's one segment `''` is neither) |
| checks: the scenario gives `[10, 11, 14, 15]`; the unit tests' `src/x/y` and `''`; `..` past the top; an absolute path; empty segments in the specifier | the rule's scenario, `packages/core/src/lint.test.ts`, and one case per other path |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, spec and interpreter checks compiled
and before the first proof attempt:

frozen: 926ad0952544f6bf56e9f3350393e199edaa92004469e115a9e978b22c5fc113
