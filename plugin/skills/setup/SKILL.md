---
name: leadline-setup
description: Set up Leadline in a repository with Cucumber feature files - write leadline.json, point it at the domain code, explain the @proves and @pattern tags, fetch code-proof and Lean, and add the GitHub Actions check. Use for "set up leadline", "add rule proofs to this repo", or "add the leadline CI check".
---

# Leadline: set up a repository

Leadline proves Gherkin `Rule:` blocks against the pure domain functions they describe. It suits a
ports-and-adapters layout: rules are proved about the domain core, never about adapters or I/O.

## Steps

1. **Find the domain code and the feature files.** Look for the pure core: folders named `domain`,
   `core` or `model`, with no imports of HTTP, databases, the file system or the clock. Ask the user
   when the layout is unclear: the domain globs decide what Leadline may prove.
2. **Write the config.** Run `leadline init --languages <typescript,java,python>` (the CLI is
   `<this skill's folder>/../../bin/leadline` if `leadline` is not on PATH). Then edit `leadline.json`:
   - `features`: globs for the `.feature` files.
   - `domain.<language>`: globs for the domain sources. Exclude tests with `!` globs, such as
     `"!**/*.test.ts"`.
   - `policy.mode`: start with `advisory` (missing or stale evidence warns) and move to `enforced`
     once the team proves rules before pushing.
   - `policy.scope`: `tagged` (the default) checks the functions that rules name; `exported` also
     asks for a rule on every exported function in the domain globs, and reports each one without
     (a warning in advisory mode, a failure in enforced mode). Start with `tagged`.
   - `policy.minRulesPerFunction`: how many rules each tagged function needs before lint stops warning.
   - `codeProof.commit`: leave the default unless the user pins another code-proof commit; every
     proof is re-checked against this commit's Lean package.
3. **Explain the tags** with one real rule from their feature files:

   ```gherkin
   @proves:calculateFee @pattern:bounds
   Rule: The fee is never negative and never exceeds the cap
     Assumes: balance is a whole number of cents
     Assumes: the cap is positive

     Scenario: overdrawn account
       Given a balance of -500 cents
       Then the fee is 0
   ```

   - `@proves:<function>` names the function: `name`, `module.name`, or `Class.method(type,type)` for
     a Java overload. Several `@proves` tags make one rule cover several functions.
   - `@pattern:<name>` is one of `bounds`, `conservation`, `round-trip`, `idempotent`, `monotonic`,
     `total`.
   - `Assumes:` lines state the inputs the rule is about. A rule without them warns in lint.
   - The rule id is the rule text, slugged (`fee-never-negative-never-exceeds-cap`); an `@id:<id>`
     tag fixes it so the text can change without orphaning evidence.

   Draft rules only with the user: a person approves every rule before it is proved.
4. **Check.** Run `leadline lint`, then `leadline plan`. Fix every `unresolved-symbol` error by
   adjusting the tag or the domain globs, never by widening the globs to include adapters.
5. **Fetch code-proof and Lean.** Run `<this skill's folder>/../../bin/fetch-code-proof.sh` to put the
   pinned code-proof in `.leadline/code-proof`, and add `.leadline/code-proof/` and `.code-proof/` to
   `.gitignore` (or, if the organization reviews third-party code, add code-proof as a git submodule
   at `.leadline/code-proof`, at the pinned commit: Leadline checks the commit of the copy it uses, so
   a plain copy without git is refused). Then
   `<this skill's folder>/../../bin/install-lean.sh .leadline/code-proof/skills/code-proof/breeze`.
   In a Claude Code cloud environment, put both commands in the environment's setup script so every
   session starts with Lean ready.
6. **Add the CI check.** Create `.github/workflows/leadline.yml`:

   ```yaml
   name: leadline
   on:
     pull_request:
     push:
       branches: [main]
     schedule:
       - cron: '17 4 * * 1'   # weekly re-check of all evidence
   permissions:
     contents: read
   jobs:
     verify:
       runs-on: ubuntu-latest
       timeout-minutes: 20
       steps:
         - uses: actions/checkout@v7
           with:
             fetch-depth: 0
         - uses: hkd987/leadline@main
   ```

   The action re-checks with Lean only the evidence a pull request touches, and everything on push
   and on the schedule; when no evidence needs a re-check it skips installing Lean, so most pull
   requests cost seconds.
7. **Hand over.** Tell the user the next step is the `leadline-prove` skill ("prove the pending
   rules"), and that `leadline verify` will warn until the rules have evidence.
