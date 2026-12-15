# state.ts (`evaluatePolicy`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `Verdict` (`0 \| 1 \| 2`) | unbounded `Int`; `pre` restricts every verdict to `0..2` | exact |
| `verdicts: readonly Verdict[]` | global array `vs`; a call on the first `n` verdicts passes `n` and reads `vs[0..n)` | exact |
| `for (const v of verdicts)` | `WHILE (V "i" <? V "n")` with `v` read as `vs[i]` | exact |
| `v > worst` | integer comparison `>?` | exact |
| `let worst: Verdict = PASS` | `"worst" ::= 0` | exact |
| no entry point | harness `main`: global `a = evaluatePolicy(first n verdicts)`, `b = evaluatePolicy(all n + 1)` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `0 ≤ n` | the first call takes a (possibly empty) prefix |
| `pre`: every `vs[k]` in `0..2` | Assumes: "each verdict is 0 (pass), 1 (warn) or 2 (fail)"; the `Verdict` type |
| `a ≤ b` | rule: adding a verdict never improves the check (pattern `monotonic`) |
| `0 ≤ a`, `b ≤ 2` | the result is a `Verdict`; with `a ≤ b ≤ 2`, `a = 2` (fail) forces `b = 2` |
| checks: `[0,0,2] ↦ (0,2)`, `[1,2,0] ↦ (2,2)`, `[2] ↦ (0,2)` | the rule's scenarios |

## Frozen

Leadline's bootstrapping spike: the encoding, spec and interpreter checks were written and
compiled first; the hash was taken after the proof attempts began, not before as the lane asks.
The specification text did not change during the proof attempts.

frozen: 192707e3cc0011530f63787bec0ba739b3cbe754dd0559739f54a4339d2dff18
