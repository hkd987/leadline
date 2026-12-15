# state.ts (`assess`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `ruleKey(x)` (`gherkin.ts`): the string `${x.symbol}#${x.ruleId}` | one integer per key: equal keys get equal integers, and `<` and `>` on the integers order them as on the strings | exact: `assess` only compares keys, with `===` (the `Map`) and with `<` and `>` (the sort); any finite set of strings has such a numbering |
| `input.rules`, read through `ruleKey(rule)` | the rule keys in input order, global array `rk` of length `nr` | exact for the keys; the rule objects are covered by the row on the other fields |
| `input.entries`, read through `ruleKey(e)` | the entry keys in input order, global array `ek` of length `ne` | exact for the keys, as above |
| `new Map(input.entries.map((e) => [ruleKey(e), e]))` | `ek` with a deletion mark per entry, global array `del`, every mark 0 at the start (harness state, in `pre`) | exact under the Assumes line "no two entries share a key": a `Map` built from distinct keys holds every entry, in input order |
| `entries.get(key)` and `entries.delete(key)` | `find(key)`: the index of the undeleted entry with this key, or -1; then `del[f] := 1` when it is found | exact: `get` gives that entry, `delete` removes it, and deleting a key that is not there does nothing (`WHEN f >= 0`) |
| `out.push({ key, … })` in both loops | `out[m] := key; m := m + 1`, global array `out` of capacity `nr + ne` | exact for the keys: the first loop pushes once per rule and the second once per entry left, `nr + ne` at most |
| `for (const [key, entry] of entries)` | `j` from 0 to `ne`, skipping entries marked deleted | exact: a `Map` iterates in insertion order and skips deleted keys |
| `out.sort((a, b) => (a.key < b.key ? -1 : a.key > b.key ? 1 : 0))` | `sortKeys`: insertion sort of `out[0..m)` by key, ascending; the inner loop's condition `q > 0 && out[q-1] > out[q]` is evaluated in its body with the flag `go` | exact: under `pre` the keys pushed are distinct (rule keys are, and an entry key is pushed only when no rule has it), so every sort by this comparator gives the same order |
| each assessment's `state`, `rule`, `entry` and `reasons`, and the maps `input.current` and `input.rechecks` they come from | not encoded | exact for the rule's property: they never change which keys are pushed or how often, and computing them cannot throw. `Map.get` and `?? 'not-run'` cannot; `classifyEntry` (state.ts lines 30–48) reads `entry` and `current` only after checking that they are defined, and returns a state on every path; `staleReasons` is called only when both are defined, and reads two fields of each; the object literal and its spread cannot throw |
| no entry point | harness `main`: the body of `assess` over `rk` and `ek`; the keys assessed are `out[0..m)` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `0 ≤ nr`, `0 ≤ ne` | harness: the sizes of the two inputs |
| `pre`: the keys of `rk` are distinct, and so are the keys of `ek` | Assumes: "no two rules share a key, and no two entries share a key" |
| `pre`: every mark of `del` is 0 | harness: the `Map` starts with every entry in it |
| `post`: each rule's key appears exactly once among the keys assessed | rule: "Every rule … is assessed exactly once" (pattern `conservation`) |
| `post`: each entry's key that is no rule's appears exactly once among the keys assessed | rule: "every entry without a rule is assessed exactly once" |
| `post`: every key assessed is a rule's or an entry's | pattern `conservation`: nothing comes out that did not go in |
| Assumes: "hashes are compared as opaque strings" | no conjunct: hashes only feed each assessment's `state` and `reasons`, which the rule's property does not read (row on the other fields) |
| checks: the scenario, rules 1 ("fee#a") and 2 ("fee#b") with evidence for 2 and 3 ("old#c"), `↦ [1, 2, 3]`; `[5, 1]`, `[9, 1, 0]` `↦ [0, 1, 5, 9]`; no entries, and no rules; `post` accepts the scenario's keys and rejects a missing, a repeated and a foreign key | the rule's scenario ("fee#a missing, fee#b proved, old#c orphaned", in key order), the sort, and one plausible wrong output per conjunct |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, the spec, the interpreter checks and the
native-run check compiled, and before the first proof attempt:

frozen: 8b535627f9273ee445bdc65ac47f75878b01d71fa2ddad03cac4520239e99314
