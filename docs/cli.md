# CLI reference

<!-- Generated from packages/cli/src/commands.ts by `pnpm gen:docs`. Do not edit by hand. -->

Exit codes: `0` pass, `1` failed check, `2` usage or config error.

## `leadline init [flags]`

Write leadline.json and the .leadline/ folder.

| Flag | Meaning |
| --- | --- |
| `--languages <list>` | Comma-separated languages: typescript, java, python (default: typescript). |
| `--code-proof-commit <sha>` | code-proof commit to pin (default: the commit Leadline is tested with). |
| `--force` | Overwrite an existing config file. |

## `leadline plan [flags]`

List rule and function pairs that are new, stale or missing evidence.

| Flag | Meaning |
| --- | --- |
| `--since <ref>` | Only pairs whose rule or source changed since this git ref. |
| `--json` | Print machine-readable JSON instead of text. |
| `--config <file>` | Config file to use (default: leadline.json). |

## `leadline record <breeze-run-dir> [flags]`

Validate one Breeze run and copy its evidence, with hashes, into the manifest.

| Flag | Meaning |
| --- | --- |
| `--rule <symbol#rule-id>` | The rule the run is for (default: read from the run folder name). |
| `--duration <seconds>` | Wall-clock time the proof attempt took, for cost reporting. |
| `--regression-test <path>` | Regression test written for a counterexample. |
| `--code-proof <dir>` | code-proof checkout or installed skill at the pinned commit (default: $LEADLINE_CODE_PROOF, .leadline/code-proof, ~/.claude/skills/code-proof or ~/.agents/skills/code-proof). |
| `--any-code-proof` | Record even when the code-proof copy is not at the pinned commit; the entry names the commit it was at, or "unknown". |
| `--json` | Print machine-readable JSON instead of text. |
| `--config <file>` | Config file to use (default: leadline.json). |

## `leadline verify [flags]`

Check the manifest is complete and fresh and re-check the evidence; exit 1 on failure.

| Flag | Meaning |
| --- | --- |
| `--changed-since <ref>` | Re-check only evidence changed since this git ref; hashes are checked for all. |
| `--no-recheck` | Check hashes only; skip Lean, the proof checker and replays. The report says so. |
| `--jobs <n>` | Proof checks to run at once (default: the number of CPU cores). |
| `--no-cache` | Run every proof check, even one that passed on this machine before with the same files, code-proof commit and Lean toolchain. |
| `--code-proof <dir>` | code-proof checkout or installed skill at the pinned commit (default: $LEADLINE_CODE_PROOF, .leadline/code-proof, ~/.claude/skills/code-proof or ~/.agents/skills/code-proof). |
| `--json` | Print machine-readable JSON instead of text. |
| `--config <file>` | Config file to use (default: leadline.json). |

## `leadline status [flags]`

Summarize rules, evidence and states for people, or as JSON for dashboards.

| Flag | Meaning |
| --- | --- |
| `--json` | Print machine-readable JSON instead of text. |
| `--config <file>` | Config file to use (default: leadline.json). |

## `leadline lint [flags]`

Check feature files and tagged functions: patterns, Assumes: lines, async, adapters and I/O.

| Flag | Meaning |
| --- | --- |
| `--json` | Print machine-readable JSON instead of text. |
| `--config <file>` | Config file to use (default: leadline.json). |
