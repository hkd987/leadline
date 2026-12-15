# Leadline

Rule-level code proof for Cucumber projects, in TypeScript, Java and Python.

A team writes a `Rule:` in Gherkin and tags it with the function it constrains. An agent uses
[code-proof](https://github.com/facebookresearch/code-proof)'s Breeze lane to prove the rule on a model
of the function or find a counterexample in the real code. CI then re-checks the committed evidence
with no LLM calls.

Leadline wraps code-proof and does not fork it. It adds what code-proof lacks: a mapping from rules to
functions, a manifest that detects stale proofs, and a deterministic CI check.

> **Status: under construction (milestone 1, core CLI).** The core model, config and manifest formats
> are in place. Commands are landing one at a time; see [docs/cli.md](docs/cli.md).

## Writing a provable rule

```gherkin
Feature: Advisory fee

  @proves:calculateFee @pattern:bounds
  Rule: Fee is never negative and never exceeds the cap
    Assumes: balance is zero or greater

    Scenario: Large balance
      Given a balance of 5,000,000
      When the fee is calculated
      Then the fee is 12,500
```

| Element | Meaning |
| --- | --- |
| `Rule:` line | A statement that holds for every valid input |
| `@proves:<symbol>` | The function the rule constrains: `name`, `module.name`, or `Class.method(long)` for Java overloads. Several tags are allowed for a rule over several functions, such as a round trip; evidence is stored under the first. |
| `@pattern:<name>` | The catalog pattern: `bounds`, `conservation`, `round-trip`, `idempotent`, `monotonic` or `total` |
| `@id:<rule-id>` | Optional. Pins the rule id so rewording the rule makes its proof stale rather than orphaned |
| `Assumes:` lines | Preconditions: which inputs count as valid |

The rule id defaults to a slug of the rule text without filler words:
`Fee is never negative and never exceeds the cap` → `fee-never-negative-never-exceeds-cap`.
Evidence for it lives in `.leadline/evidence/calculateFee/fee-never-negative-never-exceeds-cap/`.

## What a result means

A counterexample is a fact about the real code; a proof is a fact about a model of the code.

| Result | What it establishes | What it rests on |
| --- | --- | --- |
| Refuted, replayed | The real function breaks the rule for a specific input, or the rule is wrong | Running the real code |
| Proved | The rule holds for every input of the Lean model of the function | The LLM's encoding of the function, a sample-based differential test, the simplifications in `LEDGER.md`, and a human-approved rule |
| Inconclusive | Nothing | Nothing |

Leadline reports a proved rule as "rule proved on model (Breeze)", never as "verified" or
"guaranteed". A proved rule does not replace a test.

## Exit codes

`0` pass, `1` failed check, `2` usage or config error.

## Development

```sh
pnpm install
pnpm check        # lint, typecheck, test (100% coverage), build, architecture check
pnpm affected     # the same, only for projects changed since main
```

The code follows a ports-and-adapters layout enforced by [architecture.json](architecture.json):
`core` (pure, synchronous, total) ← `ports` ← `adapters` ← `cli`. Decisions are recorded in
[docs/adr](docs/adr).

## License

Apache-2.0.
