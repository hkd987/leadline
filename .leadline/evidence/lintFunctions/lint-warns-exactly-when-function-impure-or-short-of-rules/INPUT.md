# Input

## Function under test

`export function lintFunctions(input: LintInput): readonly Problem[]` in
`packages/core/src/lint.ts` of the Leadline repository, revision `482abda` (file SHA-256
`a33d3e2fe01e69ce307d0f4a4e010f97f2933ad64a4ebb2d11b20992714cd633`), copied unchanged as
`lint.ts`. It calls `adapterImport` (same file; it has its own rule), `Array.prototype.flatMap`,
`filter` and `includes`, `Set`, `Array.prototype.sort` and `Map.prototype.get`.

```ts
/** Facts about one tagged function that lint needs, as a language adapter reports them. */
export interface FunctionFacts {
  readonly id: string;
  readonly language: Language;
  readonly file: string;
  readonly line: number;
  readonly isAsync: boolean;
  readonly nondeterminism: readonly string[];
  /** Imports of the function's file, as written. */
  readonly imports: readonly string[];
}

export interface LintInput {
  readonly rules: readonly Rule[];
  /** Facts per `@proves` symbol that resolved. */
  readonly functions: ReadonlyMap<string, FunctionFacts>;
  readonly minRulesPerFunction: number;
  readonly inDomain: (path: string) => boolean;
}

/**
 * Findings about tagged functions: v1 proves pure, synchronous functions only, so async
 * functions, clock and randomness reads, and imports of I/O or adapters are flagged.
 */
export function lintFunctions(input: LintInput): readonly Problem[] {
  const problems: Problem[] = [];
  const symbols = [...new Set(input.rules.flatMap((r) => [r.symbol, ...r.alsoProves]))].sort();
  for (const symbol of symbols) {
    const facts = input.functions.get(symbol);
    if (facts === undefined) {
      continue;
    }
    const location: Location = { file: facts.file, line: facts.line };
    const warn = (code: string, message: string): void => {
      problems.push({ severity: 'warning', code, message: `${symbol}: ${message}`, location });
    };
    if (facts.isAsync) {
      warn('async-function', 'is async; v1 proves synchronous functions only');
    }
    for (const read of facts.nondeterminism) {
      warn('nondeterministic', `reads ${read}; pass the value in as an argument so the function stays pure`);
    }
    for (const specifier of facts.imports) {
      const why = adapterImport(facts.language, facts.file, specifier, input.inDomain);
      if (why !== undefined) {
        warn('imports-adapter', `its file ${why}; v1 proves pure functions only`);
      }
    }
    const count = input.rules.filter((r) => r.symbol === symbol || r.alsoProves.includes(symbol)).length;
    if (count < input.minRulesPerFunction) {
      warn('too-few-rules', `has ${count} rule${count === 1 ? '' : 's'}; the policy asks for at least ${input.minRulesPerFunction}`);
    }
  }
  return problems;
}
```

`Rule` (`packages/core/src/model.ts`) has, among other fields, `symbol: string` and
`alsoProves: readonly string[]`; only these two are read. `minRulesPerFunction` comes from
`policy.minRulesPerFunction`, which `readConfig` reads as an integer of at least 1.

## The rule (Leadline, `features/core/lint.feature`)

```gherkin
@proves:lintFunctions @pattern:total @id:lint-warns-exactly-when-function-impure-or-short-of-rules
Rule: Lint warns about a tagged function exactly when it is async, nondeterministic, imports an adapter or has too few rules
  Assumes: whether an import ties a function to an adapter is a yes or no for each import
```

Pattern `total`: the function is defined on every input its precondition admits, and here it
also says exactly which tagged functions get a warning.

## Informal specification, one sentence at a time

1. Rule: lint warns about a tagged function exactly when it is async, nondeterministic, imports an
   adapter or has too few rules.
2. Assumes: whether an import ties a function to an adapter is a yes or no for each import (what
   `adapterImport` answers is taken as given; its own rule covers when it says yes).
3. Doc comment: v1 proves pure, synchronous functions only, so async functions, clock and
   randomness reads, and imports of I/O or adapters are flagged.
4. A tagged function is a name some rule mentions, as its `symbol` or in `alsoProves`, whose facts
   resolved (`LintInput.functions`: "Facts per `@proves` symbol that resolved"); a name without
   facts gets no warning.
5. "Too few rules": fewer rules name it than `minRulesPerFunction`.

## Tests

The rule's scenario (`features/step_definitions/lint.steps.ts`) and the unit tests
(`packages/core/src/lint.test.ts`):

| rules | functions | min | expected |
|---|---|---|---|
| one rule for `fee` | `fee`, async, pure otherwise | 2 | `async-function`, `too-few-rules` |
| `f`; `g` also proving `f`; `missing` | `f` async, reads `Date.now`, imports `node:fs` and `./ok.ts`; `g` pure | 2 | `f`: async, nondeterministic, imports-adapter; `g`: too-few-rules; `missing`: nothing |
| one rule for `f` | `f` pure | 1 | nothing |
| two rules for `f` | `f` pure | 3 | `f: has 2 rules; …` |

## Inputs and outputs

- Input: the rules, a map from symbol to facts, `minRulesPerFunction` and the `inDomain`
  callback.
- Output: the warnings, grouped by name in sorted order.

## What the source leaves unspecified

- Duplicate names across rules: the `Set` keeps each name once, so a function is checked once
  however many rules name it.
- The order of the warnings: names in string order, then async, reads, imports, rule count. The
  rule does not concern order, and the encoding does not fix it.
