# lint.ts (`lintFunctions`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `input.rules: readonly Rule[]` | `R` rules: `rs[r]` the symbol, `aps[aoff[r] .. aoff[r] + nap[r])` the `alsoProves` list, all lists laid end to end in `aps` (length `A`) | exact: only `symbol` and `alsoProves` are read |
| symbols, strings compared only for equality (`===`, `includes`, `Map.get`, `Set`) | one integer per distinct string | exact |
| `symbols = [...new Set(rules.flatMap((r) => [r.symbol, ...r.alsoProves]))].sort()` | input array `sym` of length `S`; `pre` says it lists each name the rules mention exactly once and nothing else | over: any order is allowed, where the code takes one (string order); the order changes only the order of the problems |
| `input.functions: ReadonlyMap<string, FunctionFacts>` | `F` entries: key `fid[i]`, facts `isAsync[i]`, `nnd[i]`, `ioff[i]`, `nim[i]`; `pre` says the keys are distinct | exact |
| `functions.get(symbol)` and `facts === undefined` → `continue` | procedure `lookup`: the position of the entry with that key, or -1; `WHEN i >= 0 (…)` | exact |
| `facts.isAsync: boolean` | `isAsync[i]`, 1 true, 0 false | exact |
| `facts.nondeterminism: readonly string[]`, one warning per entry | `nnd[i]`, its length, added to the count | exact (projection: the strings go only into the messages) |
| `adapterImport(facts.language, facts.file, specifier, input.inDomain) !== undefined` for each import | `ans[ioff[i] + t]`, any yes (1) or no (0) for each of the `nim[i]` imports; procedure `adapters` counts the yeses | over: the real answer depends on the language, file, specifier and domain globs; any answer is allowed, so the rule is proved whatever `adapterImport` says (it has its own rule) |
| `facts.language`, `facts.file`, the import specifiers, `input.inDomain` | not encoded: they are read only by `adapterImport` | over (as the row above) |
| `facts.file`, `facts.line` in the location; `id` | not encoded: they go only into each problem's location | exact (projection: the rule reads which functions are warned about) |
| `rules.filter((r) => r.symbol === symbol \|\| r.alsoProves.includes(symbol)).length` | procedure `ruleCount`: a loop over the rules, `includes` a scan of the rule's `alsoProves`, short-circuit kept | exact |
| `input.minRulesPerFunction: number`, read only by `count < min` | the integer global `min` | exact: `count` is an integer from 0 to `R`, so for any number `m`, `count < m` equals `count < m'` for the integer `m'` = ⌈m⌉ clamped to [0, R + 1] (0 for `NaN`); `readConfig` gives an integer ≥ 1 |
| `problems`, the warnings pushed: one if async, one per nondeterministic read, one per flagged import, one if `count < min` | `w[q]`, the number of warnings pushed for `sym[q]` | exact (projection: codes, messages, locations and order are not encoded; the rule reads whether a function is warned about) |
| no entry point | harness `main`: `t = lintFunctions()` from the globals | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `S, R, A, F, NA ≥ 0`; each rule's `alsoProves` and each function's imports lie inside `aps` and `ans` | array lengths and the layout of the lists |
| `pre`: `isAsync[i]` is 0 or 1; `nnd[i] ≥ 0` | `isAsync: boolean`; a length |
| `pre`: every `ans` entry is 0 or 1 | Assumes: "whether an import ties a function to an adapter is a yes or no for each import" |
| `pre`: the keys `fid` are distinct | a `Map` has distinct keys |
| `pre`: `sym` holds distinct names, each named by some rule, and every `rs[r]` and `alsoProves` entry is in `sym` | `symbols` is the `Set` of names the rules mention |
| `post`: for every name a rule mentions (`rs[r]`, or an `alsoProves` entry), if no facts have that key, no warning for it | a tagged function is one a rule names whose facts resolved (`LintInput.functions`: "Facts per `@proves` symbol that resolved"); `continue` |
| `post`: if the facts at `i` have that key, a warning for it exactly when `isAsync[i] = 1`, `nnd[i] > 0`, some import's answer is 1, or fewer than `min` rules name it (`rulesNaming`) | rule: "Lint warns about a tagged function exactly when it is async, nondeterministic, imports an adapter or has too few rules" |
| checks: the scenario (`fee`, async, 1 rule, 2 asked for: 2 warnings); the unit tests (`f` 3 warnings, `g` 1, `missing` none; a pure function with enough rules none; 2 rules with 3 asked for one); `post` accepts the scenario's result and rejects one without warnings | the rule's scenario and `lint.test.ts` |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, spec and interpreter checks compiled
and before the first proof attempt:

frozen: 5389d55c2b237c833b20548d5dbb5b2386f20938b137feb313b87ef4a1383942
