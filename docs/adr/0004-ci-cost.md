# 4. CI cost

Date: 2026-12-15 · Status: accepted

CI minutes are limited, so every workflow change is weighed against its minutes.

## Decision

- **One job** (`.github/workflows/ci.yml`): one runner, one install, lint, typecheck, test and build
  for the projects Nx says are affected, then the workspace-level checks. No matrix.
- Runs on pushes to `main` and on pull requests only, not on pushes to other branches. Documentation-only
  changes do not trigger it. A newer push cancels a running check for the same branch or pull request.
- `timeout-minutes: 10`. pnpm's store is cached by `actions/setup-node`. No Nx Cloud, no remote cache.
- Actions are pinned by commit.
- **Lean only when needed.** `leadline verify` re-checks evidence with Lean, whose toolchain is a
  600 MB download and 3 GB unpacked, too big to cache usefully. The hash check (`verify
  --no-recheck`, about a second) runs in `ci.yml` on every change. The Lean re-check lives in a
  separate workflow, `.github/workflows/leadline.yml`, whose `paths` filter means it does not even
  start unless `.leadline/evidence/**` or `leadline.json` changed; it then re-checks only the evidence
  that changed, or all of it when the pinned code-proof commit changed.
- Re-checks run one per CPU core. The action passes `--no-cache`: the cache of passed checks is for
  people's machines, and CI, where trust is decided, always runs Lean.
- A full re-check of all evidence runs once a month, not on every push. With pinned code-proof and
  Lean, a re-check of unchanged evidence can only differ through the runner image, so monthly is
  enough.
- The published action (`action.yml`) follows the same rules for users: it installs Leadline's eight
  runtime packages and runs it from source (no build step), and installs Lean only when evidence
  needs a re-check.

## Measured

- `ci.yml` on the first full run: 47 seconds, including install, every project's lint, typecheck,
  tests and build, and the root checks (architecture, cucumber, `leadline lint` and the hash check).
- A Lean re-check of two pieces of evidence, with Lean already installed: about 8 seconds.
- The `leadline.yml` job on GitHub, re-checking this repository's one proof: 35 seconds in all.
  Installing Lean and building Breeze's package took 24 seconds, installing Leadline 1 second,
  and the re-check 4 seconds. No cache is needed at this size.
- A full Lean re-check of all 30 rules on a 4-core machine, with no cache and 4 jobs: about
  3 minutes. Re-checks run in parallel up to the runner's core count, so the monthly full run and a
  change of the code-proof pin stay within the job's 20-minute timeout.

## Consequences

A change that affects every project (for example `tsconfig.base.json`) runs everything. Workflows
must keep this shape; adding a job needs a record that says what it costs.
