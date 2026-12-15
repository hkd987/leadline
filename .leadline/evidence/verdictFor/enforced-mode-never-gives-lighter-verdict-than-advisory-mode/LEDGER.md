# state.ts (`verdictFor`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `State` (the eight strings of `STATES`) | its index in `STATES`, an unbounded `Int`; `pre` restricts it to `0..7` | exact: the code only compares the state with the eight literals |
| `Mode` (`'advisory' \| 'enforced'`) | 0 for `'advisory'`, 1 for `'enforced'` | exact: the code only asks `mode === 'advisory'`, which the encoding asks as `mode == 0` |
| `signedOff: boolean` | 0 for `false`, any other value `true` (`signedOff != 0`) | exact |
| `Verdict` (`PASS`, `WARN`, `FAIL`) | the integers 0, 1 and 2, the constants' own values | exact |
| the `switch` and its case groups | one `WHEN (state == k₁ \|\| …) RETURN …` per group, in source order | exact: the groups are disjoint, so their order does not matter |
| `mode === 'advisory' ? WARN : FAIL` (stale, missing, orphaned) | `WHEN (group && mode == 0) RETURN 1 ;; WHEN (group) RETURN 2` | exact |
| `mode === 'advisory' \|\| signedOff ? WARN : FAIL` (inconclusive) | `WHEN (state == 4 && (mode == 0 \|\| signedOff != 0)) RETURN 1 ;; WHEN (state == 4) RETURN 2` | exact |
| no case matches (a string outside `STATES`): the function falls off the end, `undefined` | `RETURN -1` | exact: -1 is no verdict, as `undefined` is none |
| no entry point | harness `main`: `a = verdictFor(s, advisory, so)`, `b = verdictFor(s, enforced, so)` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `s` in `0..7` | Assumes: "the state is one of the eight Leadline states"; the `State` type |
| `pre`: `so` is 0 or 1 | the `signedOff: boolean` parameter |
| `post`: `0 ≤ a` and `b ≤ 2` | the `Verdict` return type: both results are verdicts |
| `post`: `a ≤ b` | rule: "Enforced mode never gives a lighter verdict than advisory mode" (pattern `monotonic`; verdicts are ordered by severity, `PASS < WARN < FAIL`) |
| checks: `(missing, false) ↦ (1, 2)`; one state of each other group; `post` rejects `(2, 1)` and `(1, 3)` | the rule's scenario, "a "missing" rule gets "warn" in advisory mode and "fail" in enforced mode", and one plausible wrong output per conjunct |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, the spec, the interpreter checks and the
native-run check compiled, and before the first proof attempt:

frozen: 044453d6be24748996450ea77129ac458deb83e225ebae05ccd42906b6bb4b8f
