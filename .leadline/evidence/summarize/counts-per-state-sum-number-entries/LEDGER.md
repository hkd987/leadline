# state.ts (`summarize`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `State` (eight string literals of `STATES`) | its position in `STATES`, `0..7`; states are only used as keys of `counts` | exact |
| `states: readonly State[]` | global array `ss` of length `n` | exact |
| `for (const s of states)` | `WHILE (V "i" <? V "n")` with `s` read as `ss[i]` | exact |
| `counts`, a record of eight numbers set to 0 | eight locals set to 0 | exact |
| `counts[s] += 1` | `IF` chain on the code of `s`, adding one to the matching local; a code outside `0..7` changes nothing (`pre` excludes it) | exact under `pre` |
| `number` counts | unbounded `Int`: a count is at most `states.length`, far below 2^53 | exact |
| returned `{ ...counts, total: states.length }` | nine global scalars written after the loop, `total` from `n` | exact |
| no entry point | harness `main`: `summarize(n)` on all of `ss` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `0 ≤ n` | an array length |
| `pre`: every `ss[k]` in `0..7` | Assumes: "every state is one of the eight Leadline states"; the `State` type |
| the eight counts sum to `total` | rule: "The counts per state sum to the number of entries" (pattern `conservation`) |
| `total = n` | "the number of entries": `total` is `states.length` |
| checks: `[0,0,1,2,6] ↦ (2,1,1,0,0,0,1,0; 5)`, `[] ↦ 0…0`, `[7,5,3,4] ↦ (0,0,0,1,1,1,0,1; 4)` | the rule's scenario, the empty list, one of each later state |

## Frozen

Taken with `breeze-freeze Verify.lean` after the interpreter checks compiled and before the first
proof attempt:

frozen: 2afd0be4f092e79f2377fd45e7c3d5f10b74be6722aac4f804f2ddd5fbfe1cc6
