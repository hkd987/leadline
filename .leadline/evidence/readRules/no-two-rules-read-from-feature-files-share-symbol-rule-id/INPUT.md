# Input

## Function under test

`export function readRules(features: readonly ParsedFeature[]): RuleSet` in
`packages/core/src/gherkin.ts` of the Leadline repository, revision `482abda`
(file SHA-256 `312a09d106b95dc7118384a57c543e101062b0f866de4c2cc548f4b6f250338e`),
copied unchanged as `gherkin.ts`. It calls `readRule` (same file, not exported), `ruleKey`
(same file) and `error` (same file), and uses a `Map`.

```ts
/** Reads every provable rule from parsed feature files, with the problems found on the way. */
export function readRules(features: readonly ParsedFeature[]): RuleSet {
  const rules: Rule[] = [];
  const problems: Problem[] = [];
  const seen = new Map<string, Location>();
  for (const feature of features) {
    for (const parsed of feature.rules) {
      const read = readRule(feature, parsed);
      problems.push(...read.problems);
      if (read.rule === undefined) {
        continue;
      }
      const key = ruleKey(read.rule);
      const first = seen.get(key);
      if (first === undefined) {
        seen.set(key, read.rule.location);
        rules.push(read.rule);
      } else {
        problems.push(
          error(
            'duplicate-rule',
            `Rule id "${read.rule.ruleId}" for ${read.rule.symbol} is already used at ${first.file}:${first.line}; add an @id tag.`,
            read.rule.location,
          ),
        );
      }
    }
  }
  return { rules, problems };
}

/** The key that pairs a rule with its evidence: primary symbol and rule id. */
export function ruleKey(rule: { readonly symbol: string; readonly ruleId: string }): string {
  return `${rule.symbol}#${rule.ruleId}`;
}
```

`readRule(feature, parsed)` reads one parsed rule: its `@proves:` tags (the rule's, else the
feature's), its `@pattern:` and `@id:` tags, its text and its Assumes lines. It returns a `Rule`
(symbol, rule id, location and the rest) or none, with problems. `RuleSet` is
`{ rules: readonly Rule[]; problems: readonly Problem[] }`.

## The rule (Leadline, `features/core/rules.feature`)

```gherkin
@proves:readRules @pattern:bounds
Rule: No two rules read from the feature files share a symbol and rule id
  Assumes: the feature files are any parsed Gherkin documents
```

Pattern `bounds`: a property every output keeps. Here: the rules returned never hold two with
the same symbol and the same rule id, whatever the feature files hold and whatever `readRule`
makes of each parsed rule.

## Informal specification, one sentence at a time

1. Doc comment: "Reads every provable rule from parsed feature files, with the problems found on
   the way."
2. Rule: "No two rules read from the feature files share a symbol and rule id."
3. Assumes: the feature files are any parsed Gherkin documents: no restriction on the input.
4. `ruleKey`'s doc comment: "The key that pairs a rule with its evidence: primary symbol and rule
   id." Two rules with the same key would share their evidence; the rule says this never
   happens among the rules returned.

## Tests

| input | expected | source |
|---|---|---|
| two feature files that both hold the rule "The fee is never negative" tagged `@proves:calculateFee @pattern:bounds` | 1 rule, the problem `duplicate-rule` | the rule's scenario (`features/step_definitions/rules.steps.ts`) |
| one feature holding the same rule twice (lines 3 and 20) | 1 rule, a `duplicate-rule` problem at line 20 | `packages/core/src/gherkin.test.ts`, "reports a duplicate rule id for the same symbol and keeps the first" |
| a tagged rule; a rule without `@proves`; a feature-level `@proves`; an `@id` tag; a rule with an error | the rule; no rule; the rule for the feature's symbol; the `@id` as rule id; no rule | `packages/core/src/gherkin.test.ts` |

## Inputs and outputs

- Input: a list of parsed feature files, each with feature-level tags and a list of parsed
  rules (name, line, tags, description, scenarios).
- Output: the rules read (`rules`) and the problems found (`problems`). The rule speaks of
  `rules` only.

## What the source leaves unspecified

- Which of two rules with the same key is kept: the source keeps the first, and the unit test
  checks it; the rule does not say.
- Whether a rule can be dropped for another reason than a duplicate: `readRule` drops rules
  with errors; the rule does not speak of it, and the encoding lets `readRule` return anything.
