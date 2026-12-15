# symbols.ts (`callClosure`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| the ids in `roots`, the keys of `calls` and their callees | one integer code per distinct id, `0..m-1`, numbered in the order `.sort()` puts the ids (UTF-16 code units) | exact: Assumes "function ids are compared as opaque strings", and the function uses them only as `Set` and `Map` keys (equal exactly when the strings are) and in `.sort()` |
| `roots: readonly string[]` | global array `roots` of length `r` | exact |
| `calls: ReadonlyMap<string, readonly string[]>` and `calls.get(next) ?? []` | a table of slices: the callees of code `v` are `adj[off[v]..off[v+1])`, in order, an empty slice when `v` is not a key; `e` callees in all | exact: a code that is not a key gets `[]` from `?? []`, the same as an empty slice |
| `new Set<string>()`, `seen.has(next)`, `seen.add(next)` | global array `seen` of `m` flags, all 0 at entry (`pre`); `seen[next] == 1`; `seen[next] := 1` | under: a V8 `Set` holds at most 2^24 = 16 777 216 members, and `seen.add` throws `RangeError` past that (Node 22, measured); the flags have no such limit. The retained domain is roots that reach at most 16 777 216 functions |
| `const pending = [...roots]` | the stack `st[0..sp)`, filled by a copy loop, `sp := r` | exact |
| `pending.pop()` and the test `next !== undefined` | the loop runs while `sp > 0`; its body does `sp := sp - 1` and reads `next := st[sp]` | exact: `pop()` gives `undefined` only on an empty stack, because an id is a string, never `undefined` |
| the capacity of `pending` | `st` has `r + e` slots | exact: the proof shows `sp + (callees still to push) ≤ r + (callees of the members of seen) ≤ r + e`, so no push leaves `st`; a JS array holds up to 2^32 − 1 elements, more than Node's default heap can hold |
| `pending.push(...xs)` | pushes the callees one by one, in order, onto `st` | under: V8 passes the spread elements as call arguments, and the call throws `RangeError` when one function has too many callees (Node 22: 120 000 pushed, 200 000 threw). The encoding has no such fault; the retained domain is every function calling fewer than 100 000 functions |
| `[...seen].sort()` | a loop over codes `0..m-1` writing each member of `seen` to `out[o]`; the result is `out[0..len)` | exact: the members are distinct ids, and the codes are numbered in `.sort()` order, so the sorted array is the members in increasing code order, whatever order the `Set` iterates in |
| no entry point | harness `main` is the body of `callClosure` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `m`, `r`, `e` at least 0; `off` rises from 0 to `e`; every root and callee is a code; `seen` is all 0 | the encoding: every list of ids and every map from ids to lists of ids gives such a table, and `new Set()` is empty |
| `Closed σ S`: the set `S` (bit `c` for code `c`) holds every root and every callee of its members | rule: "the roots and the functions they reach through calls"; the functions reached are the smallest such set |
| `post`: `out[0..len)` is strictly increasing | doc comment "sorted"; each id once, as a set |
| `post`: every entry is a code | the result holds ids that occur in the input |
| `post`: every root is in the result | rule: "the roots" |
| `post`: every callee of an entry is in the result | rule: "the functions they reach through calls": the result is closed under calls |
| `post`: every entry is in every closed set `S` (`S < 2 ^ m`, every set of codes) | rule: "exactly": nothing else; with the two conjuncts before it, the result is the smallest closed set, the set the roots reach |
| checks: the scenario (`a -> b, b -> c, c -> b, d -> a`, closure of `a` is `a, b, c`); from `d` all four; no roots nothing; a repeated root once; a function without calls; a self-call with repeated callees; `post` rejects a result without `c` and one with `d` | the rule's scenario, and one case per branch |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, the specification, the interpreter
checks and the native-run check compiled, and before the first proof attempt:

frozen: cb38063287c3e4da3750b400e0a8a8a56342609fce1af02700cdfd38e16174bd
