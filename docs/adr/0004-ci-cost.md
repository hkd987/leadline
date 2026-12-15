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
- **Lean only when needed.** `leadline verify` re-checks evidence with Lean, which takes minutes to
  install. Pull requests install it only when they touch evidence (`.leadline/evidence/**`) and
  re-check only that evidence; everything else gets the hash check, which needs no Lean.
- A full re-check of all evidence runs on a schedule (weekly), not on every push.

## Consequences

A change that affects every project (for example `tsconfig.base.json`) runs everything. Workflows
must keep this shape; adding a job needs a record that says what it costs.
