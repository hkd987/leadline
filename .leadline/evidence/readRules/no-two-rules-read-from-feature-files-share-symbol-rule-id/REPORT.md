# readRules — breeze lane: no bug found in the encoding

Whatever `readRule` makes of each parsed rule, the rules `readRules` returns never hold two
with the same symbol and the same rule id, and each of them is a rule `readRule` read. The
`Map` of keys already seen drops every later rule whose `ruleKey` is taken, and since the key is
a function of the symbol and the rule id, two rules kept with the same pair would have the same
key.

The Lean proof is about the while-language encoding in `Verify.lean`, not about the TypeScript
source. The step from the encoding to `gherkin.ts` goes through `LEDGER.md`; that step is an
argument, not a Lean theorem. Two of its entries are `over`: `readRule` is not encoded (any
result for each parsed rule), and strings are ids that only have to agree on equal symbols and
rule ids. The proof covers every such input, so it says nothing about how `readRule` parses a
rule; the rule does not depend on it.

## What was checked

- **Property**: every `out[t]` (`t < nout`) is a parsed rule that `readRule` read, and no two of
  them, `out[a]` and `out[b]` with `a < b`, have both the same symbol and the same rule id.
- **Inputs**: any number of parsed rules, in any number of feature files, with any result of
  `readRule` for each, and any ids for the strings as long as two rules with the same symbol and
  rule id get the same key id (what `ruleKey` gives).
- **Not checked**: termination (both loops are bounded; unproved); which of two duplicates is
  kept and why a rule is dropped, which the rule does not claim (the unit tests cover both); the
  `problems` list, which `readRules` never reads.
- **Native-run check** (`difftest/`, `run.sh`): 65 of 65 inputs agreed with the unchanged
  function run by Node 22 on parsed feature files (25 boundary cases, among them the scenario,
  the unit test, rules `readRule` skips or refuses, the same slug from two texts, an `@id`
  equal to a slug, feature-level `@proves`, `alsoProves` and three copies; 40 random cases).
  The encoding is fed what the live `readRule` gives for each parsed rule (`driver.ts --encode`,
  through `readRules` on that rule alone); `pre` and `post` held on all 65. No input lies outside
  `pre`, which every encoded case meets. None failed to run. Observable fault class: thrown
  exceptions.
- **Approximations**: `readRule` as any result per parsed rule and strings as ids (`over`); the
  rest is exact. See `LEDGER.md`.

## Evidence

`Verify.lean`, theorem `readRules_ok`, proved by weakest precondition with no procedure contract:
an outer loop invariant `OI` (the first `i` parsed rules done, `n` kept, `Kept`: each kept rule
was read and its key is in `seen`, the keys in `seen` pairwise different) and an inner one `II`
(`found` is 0 only if `seen[0..j)` lacks the key), the outer loop body in its own lemma, and a
last lemma that turns different keys into different (symbol, rule id) pairs through `pre`.
`breeze_check.py`: `PASS readRules_ok (wp proof)`, whose audit admits no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`; it takes about 12 seconds. Eleven Lean compiles
in all (budget 25): six of `Verify.lean`, one by the checker, two of a scratch file that showed
`decide` cannot settle `pre` with four nested implications (the frozen `pre` takes them as one
conjunction), and two of `difftest/Run.lean`.

The specification was frozen after the encoding, the specification and the interpreter checks
compiled, and before the proof was written; it did not change afterwards.

## Trust

| what | basis |
|---|---|
| model encoding | LLM-authored; see `LEDGER.md` |
| Lean statement and proof | `breeze_check.py` at code-proof `cfc4616`, Lean `v4.35.0` |
| source revision | Leadline `482abda`, `packages/core/src/gherkin.ts` |
