# 5. Rule identity and evidence layout

Date: 2026-12-15 · Status: accepted

## Decision

- A rule is identified by its primary `@proves` symbol and its rule id. The rule id is `@id:<id>` when
  given, otherwise a slug of the rule text with filler words removed (`a`, `an`, `and`, `are`, `be`,
  `is`, `it`, `its`, `of`, `or`, `the`, `to`), at most 64 characters. This reproduces the spec's example
  path, `fee-never-negative-never-exceeds-cap`.
- A rule may carry several `@proves` tags, for rules over several functions such as a round trip. The
  first names where evidence lives; all of them, and the domain functions they call, are covered by the
  source hash.
- Evidence lives in `.leadline/evidence/<symbol>/<rule-id>/`, with `entry.json` as the manifest entry.
  Characters outside `A-Z a-z 0-9 . _ -` in a symbol become `_` in the folder name.
- The rule hash covers the pattern, the `@proves` symbols, the rule text and the `Assumes:` lines, each
  normalized (NFC, collapsed whitespace). Changing any of them makes the evidence stale.
- The Breeze run for a rule is named `<symbol-folder>--<rule-id>`, so `leadline record` can tell which
  rule a run is for without extra flags.
- `entry.json` rejects unknown fields, so a misspelled `signOff` fails loudly instead of being ignored.
- Hashes are stamped when a run is recorded, so `record` checks that the run is about the code and the
  rule as they are: Breeze's copy of the source must match the live file, and `INPUT.md` must quote
  the `Rule:` and `Assumes:` lines word for word. It refuses a folder under `.leadline/evidence/`.
  Otherwise recording an old run on changed code would stamp an old proof with fresh hashes.
- `verify` runs each re-checked entry's differential test again on the live code (the run's copies of
  the source replaced by the live files), and fails on a disagreement. This catches a run whose copy
  was made to match after the fact.

## Consequence

Rewording a rule without an `@id` tag orphans its old evidence and leaves the new rule missing evidence.
The orphan is reported, so the change is visible in review.
