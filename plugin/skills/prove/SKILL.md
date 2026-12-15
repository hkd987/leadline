---
name: leadline-prove
description: Prove the Gherkin rules tagged @proves:<function> that are new or stale, using code-proof's Breeze lane, and record the evidence with the leadline CLI. Use for "prove the rules I changed", "prove the pending rules", "why is leadline verify failing", or before pushing a change to a tagged domain function or rule.
---

# Leadline: prove pending rules

Leadline maps Gherkin `Rule:` blocks tagged `@proves:<function>` and `@pattern:<name>` to domain
functions, and keeps committed evidence for each under `.leadline/evidence/`. This skill produces that
evidence: for each pending rule it runs code-proof's Breeze lane, then records the run with
`leadline record`. CI later re-checks the evidence with `leadline verify`, without an LLM.

Say what was shown and how: "rule proved on model (Breeze)". Never write "verified", "guaranteed" or
"correct": a Breeze proof holds on the encoding in `Verify.lean`, under the rule's `Assumes:` lines, as
far as `LEDGER.md` argues the encoding matches the source.

## Before you start

1. **The CLI.** Run `leadline --version`. If it is not on PATH, use `<this skill's folder>/../../bin/leadline`.
   Below, `leadline` means whichever works.
2. **code-proof.** This skill drives code-proof's Breeze lane, so the code-proof skill must be installed
   (`/plugin marketplace add facebookresearch/code-proof`, then `/plugin install code-proof@code-proof`).
   Leadline also needs a checkout of code-proof at the commit `leadline.json` pins, to read the Lean
   toolchain and to re-check proofs: run `<this skill's folder>/../../bin/fetch-code-proof.sh` if
   `.leadline/code-proof` is missing, and again whenever `record` or `verify` says the copy is not at
   the pinned commit (`record` refuses such a copy; `verify` warns). Pass `--code-proof <dir>` to
   `record` and `verify` when the checkout lives elsewhere.
3. **Lean.** If `lake --version` fails, run
   `<this skill's folder>/../../bin/install-lean.sh .leadline/code-proof/skills/code-proof/breeze`.
4. **A sandbox.** Breeze compiles and runs the code it checks, through difftests and replays. Work in a
   container, a cloud session or a disposable worktree, never against production credentials.

## Steps

1. **Plan.** Run `leadline plan --json` (add `--since <base>` to limit it to the rules and functions
   changed on this branch, such as `--since origin/main`). Each item of `pending` holds the rule text,
   its `Assumes:` lines, scenarios, pattern, the function's file and line, the `runName` to use and the
   evidence path. `budgetMinutesPerRule` is the time to spend on one rule. If `problems` has errors,
   fix those first (`leadline lint` explains each).
2. **Prove each pending rule**, one at a time, with the code-proof skill. Start the request with every
   decision Breeze would otherwise stop to ask, so it runs unattended:

   > Use the code-proof skill in the **breeze lane**, **sequential semantics (wp)**, **autonomous mode**.
   > Run folder: `.code-proof/breeze/<runName>`. Entry function: `<function>` in `<file>`.
   > Informal spec (a Leadline rule, pattern `<pattern>`): "<rule text>".
   > Caller domain, from the rule's Assumes: lines: <assumes, one per line>.
   > Tests: <the rule's scenarios>. Budget: <budgetMinutesPerRule> minutes and Breeze's 25 compiles.
   > The rule, word for word, to quote as is in `INPUT.md`:
   > ```gherkin
   > Rule: <rule text>
   >   Assumes: <one line per Assumes: line>
   > ```

   Turn the rule into Breeze's `pre` and `post` with `references/patterns.md`. For TypeScript or Java
   sources, follow `references/typescript.md` or `references/java.md`: Breeze's own recipes cover
   Python, C and Rust. Write the proof so it is fast to check (`references/fast-proofs.md`): CI checks
   it again on every pull request that changes it. Write the differential test to the contract below:
   `leadline verify` runs it again on the live code.
3. **Record.** When the run has a `REPORT.md`, run `leadline record .code-proof/breeze/<runName>
   --duration <seconds spent>`. `record` refuses a run that is incomplete or for another function,
   whose theorem does not match the outcome, whose copy of the source differs from the live file, or
   whose `INPUT.md` does not quote the rule's `Rule:` and `Assumes:` lines word for word. It also
   refuses a folder under `.leadline/evidence/`: evidence comes only from a run on the current code.
   Fix the run rather than the check; if the code or the rule changed since the run, prove it again.
4. **Act on the result.**
   - **Proved** ("no bug found in the encoding"): nothing more. Mention any `under` or `divergent`
     ledger rows to the user, because they limit what the proof says.
   - **Refuted** ("bug confirmed"): the counterexample replayed on the real code. Write a regression
     test for the witness in the project's own test framework and record the run again with
     `--regression-test <path>` before you change the code (`record` takes only a run of the code as it
     is). Then either fix the code and prove the rule again on the fixed code, or, if the rule is wrong,
     tell the user and let them change the rule. Never change a rule yourself to make a proof go through.
   - **Anything else** (bug suspected, spurious counterexample, inconclusive, budget spent): record it
     as it is. Enforced mode fails on inconclusive evidence until a reviewer adds a sign-off, so tell
     the user what blocked the proof: a missing `Assumes:` line, a construct the while language cannot
     express, or a function that does I/O.
5. **Check.** Run `leadline verify --changed-since <base>` (Lean re-checks the new evidence, several at
   once; a proof that passed before on this machine with the same files, code-proof commit and Lean is
   not run again), then commit `.leadline/evidence/` together with the code change. `.code-proof/`
   stays out of git.

## The differential test

Breeze's differential test (`difftest/run.sh`) compares the model with the real function on sample
inputs. `leadline verify` runs it again, on the live code, each time it re-checks an entry, so a proof
recorded from a run of other code fails there. Write it so that:

- It runs from a scratch copy of the evidence folder, at `<scratch>/examples/<folder>/`, with
  `<scratch>/lean` and `<scratch>/bin` linked to Breeze's own folders (the layout of Breeze's
  examples), the working folder `difftest/`, `BREEZE` set to Breeze's folder and `LEADLINE_REPO` to
  the project's root.
- It calls the live function: the run's copy of the source, which `verify` replaces with the live file
  of the same name, or the file under `$LEADLINE_REPO` (`references/typescript.md`).
- It exits `0` when every input agrees, `1` when some disagree, `2` when it could not run, and `3` when
  this machine cannot check it (a missing sanitizer, say), and prints its tally last on stdout as
  `difftest <name>: ...`. A disagreement or a test that cannot run fails `verify`; `3` is a note.

## Rules of the road

- A person approves every rule before it is proved. You may draft rules from scenarios, but do not
  record evidence for a rule the user has not seen.
- Prove the function as it is in the working tree. If you change the function, its evidence is stale:
  prove it again.
- Never edit `.leadline/evidence/` by hand, never weaken a Breeze spec to close a proof, and never
  record a run whose `breeze_check.py` did not print `PASS`.
- Report per rule: the state, the Breeze outcome, the time spent, and any ledger rows that are not
  `exact`.
