# Leadline

Rule-level code proof for Cucumber projects, in TypeScript, Java and Python.

A team writes a `Rule:` in Gherkin and tags it with the function it constrains. An agent uses
[code-proof](https://github.com/facebookresearch/code-proof)'s Breeze lane to prove the rule on a model
of the function or find a counterexample in the real code. CI then re-checks the committed evidence
with no LLM calls.

Leadline wraps code-proof and does not fork it. It adds what code-proof lacks: a mapping from rules to
functions, a manifest that detects stale proofs, and a deterministic CI check.

> **Status: pre-release.** The CLI, the Claude Code plugin and the GitHub Action run end to end, from
> a rule to a proof re-checked in CI, on TypeScript and Python. Leadline carries its own rules (see
> [features/core](features/core)) with `policy.scope` set to `exported`: 30 rules cover all 35
> functions exported from `packages/core`, and all 30 are proved on model, 3 of them under
> assumptions (`normalizeRuleText`, `callClosure` and `parseSymbolRef`), in
> [.leadline/evidence](.leadline/evidence). [examples/python](examples/python) holds a proof
> and a replayed counterexample. Java is parsed, linted, hashed and checked for staleness, but no Java
> rule has been proved with Breeze yet, and the TypeScript and Java examples have no evidence.
> Nothing is published to npm yet; the plugin and the action run Leadline from this repository.

## Five minutes with Leadline

1. **Install the plugins** in Claude Code:

   ```text
   /plugin marketplace add facebookresearch/code-proof
   /plugin install code-proof@code-proof
   /plugin marketplace add hkd987/leadline
   /plugin install leadline@leadline
   ```

2. **Set up the repository**: ask Claude Code to "set up leadline". The `leadline-setup` skill writes
   `leadline.json`, points it at your domain code, fetches code-proof at the pinned commit and Lean, and
   adds the CI check.
3. **Tag a rule** in a feature file (below), then ask Claude Code to "prove the pending rules". The
   `leadline-prove` skill runs `leadline plan`, proves each rule with code-proof's Breeze lane, records
   the evidence under `.leadline/evidence/` and writes a regression test for any counterexample.
4. **Commit the evidence** with the change. CI runs `leadline verify`: it checks that every rule has
   evidence for the current rule text and source, and re-checks changed evidence with Lean.

The same steps by hand: [docs/cli.md](docs/cli.md) lists every command and flag.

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
| Proved, under assumptions | The same, for the inputs and paths that the rows of `LEDGER.md` marked `under`, or `divergent` with an argument, leave in | The same, plus the argument for each of those rows |
| Inconclusive | Nothing | Nothing |

Leadline reports a proved rule as "rule proved on model (Breeze)", never as "verified" or
"guaranteed". A proved rule does not replace a test.

## In CI

```yaml
- uses: actions/checkout@v7
  with:
    fetch-depth: 0
- uses: hkd987/leadline@main
```

On a pull request the action compares hashes for every rule and re-checks with Lean only the evidence
the pull request changed, or all of it when the pull request moves the pinned code-proof commit; it
installs Lean only then. Each re-check also runs the evidence's differential test again on the live
code, so a proof recorded from a run of other code fails; `record` already refuses a run whose copy of
the source differs from the live file. Set `recheck: all` on a schedule to re-check everything. On your own machine,
`verify` runs several checks at once and skips a proof that already passed there with the same files,
code-proof commit and Lean; the action passes `--no-cache`, so CI always runs Lean. What fails depends on `policy.mode` in `leadline.json`:

| State | Advisory | Enforced |
| --- | --- | --- |
| proved | pass | pass |
| stale, missing, orphaned | warn | fail |
| inconclusive | warn | fail, unless signed off |
| refuted, recheck-failed, unresolved | fail | fail |
| an exported domain function with no rule, when `policy.scope` is `exported` | warn | fail |

Exit codes: `0` pass, `1` failed check, `2` usage or config error.

## Development

```sh
pnpm install
pnpm check        # lint, typecheck, test (100% coverage, plus an end-to-end run of the CLI), build,
                  # architecture, cucumber, dogfood
pnpm affected     # the same, only for projects changed since main
pnpm leadline -- status   # run the CLI from source on this repository
```

Leadline checks its own rules in enforced mode, with `policy.scope` set to `exported`. Changing a
function tagged `@proves`, or the text of its rule, makes the evidence stale, and `pnpm check` and
CI fail until the rule is proved again (the `prove` skill of the Claude Code plugin, then
`leadline record`). A new exported function in `packages/core` fails the check until a rule
covers it.

The code follows a ports-and-adapters layout enforced by [architecture.json](architecture.json):
`core` (pure, synchronous, total) ← `ports` ← `adapters` ← `cli`. Decisions are recorded in
[docs/adr](docs/adr).

## License

Apache-2.0.
