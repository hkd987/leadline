# gherkin.ts (`readRules`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `features: readonly ParsedFeature[]`, walked by `for (const feature of features) for (const parsed of feature.rules)` | one sequence of `np` parsed rules, numbered `0 .. np` in the order the two loops visit them, walked by one loop over `i` | exact: the loop body reads nothing of the loops but `feature` and `parsed`, and the two loops visit the parsed rules in this order |
| `readRule(feature, parsed)` | not encoded: any result for each parsed rule. `has[i]` is not 0 when it returns a rule; `sym[i]`, `rid[i]` and `key[i]` are that rule's symbol, rule id and key; its problems are left out | over: whatever `readRule` returns for a parsed rule is among the inputs, as are results it never gives. The proof holds for every one of them, so it says nothing about how `readRule` parses |
| strings (symbol, rule id, key) | an `Int` id per string; `pre` asks only that two rules read with the same symbol and the same rule id have the same key id | over: `ruleKey` is a function of the symbol and the rule id, so the real keys meet `pre`; `pre` also admits two different keys with one id, which only makes the encoding drop more rules as duplicates |
| `ruleKey(read.rule)` | `key[i]` | exact: `ruleKey` is pure and `readRules` only compares its value with the keys in `seen` |
| `const seen = new Map<string, Location>()`, `seen.get(key)`, `seen.set(key, location)` | the list `seen[0..s)` of the keys set, in order; `get` is the inner loop's search from the start (`found` is 1 when it finds the key), `set` of a key not yet there appends it at `s` | exact: a `Map` with string keys compares them by value; `get` gives `undefined` exactly when the key was never set, since a `Location` is an object; `set` is only called for a new key |
| `rules.push(read.rule)` | `out[n] := i`, then `n := n + 1`: the index of the parsed rule whose rule is kept; the harness stores `rules.length` in `nout` | exact: the rule pushed is `readRule`'s result for parsed rule `i`, so its symbol and rule id are `sym[i]` and `rid[i]` |
| `problems` | not encoded, except a count `ndup` of the `duplicate-rule` problems, which only the checks and the native-run check read | exact for the rule: `readRules` only appends to `problems` and never reads it, so it does not change which rules come back |
| array lengths, indices, counts | unbounded `Int`; `seen` and `out` are declared with length `np` | exact: at most `np` rules are kept |

## Spec

| conjunct | source |
|---|---|
| `pre`: `np ≥ 0` | the number of parsed rules |
| `pre`: two parsed rules read with the same symbol and the same rule id have the same key | `ruleKey` returns `` `${rule.symbol}#${rule.ruleId}` ``, a function of the two |
| `pre` asks nothing of the feature files or of what `readRule` returns | Assumes: "the feature files are any parsed Gherkin documents" |
| `post`: each `out[t]`, `t < nout`, is a parsed rule `< np` that `readRule` read (`has` not 0) | the rules returned are rules read from the feature files |
| `post`: no two `out[a]`, `out[b]`, `a < b < nout`, have both the same symbol and the same rule id | rule: "No two rules read from the feature files share a symbol and rule id" (pattern `bounds`) |
| checks: the same rule in two feature files gives one rule and one `duplicate-rule`; a parsed rule `readRule` skips is skipped; different rule ids are both kept; three copies give one rule and two problems; no parsed rules give none; equal keys drop the second rule even when the symbols differ; `post` accepts the scenario's result and rejects keeping both copies or a skipped rule; `pre` rejects equal symbols and rule ids with different keys | the rule's scenario, the unit test "reports a duplicate rule id for the same symbol and keeps the first" in `packages/core/src/gherkin.test.ts`, boundary cases |

The rule says nothing about which of two duplicates is kept, nor that a rule is only dropped
for a duplicate; `post` does not either. The unit tests cover both.

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, the specification and the interpreter
checks compiled, and before the first proof attempt:

frozen: e07924836bf56bef471558596e85de8b6b55844dda6a7b10e9214a065e0eada3
