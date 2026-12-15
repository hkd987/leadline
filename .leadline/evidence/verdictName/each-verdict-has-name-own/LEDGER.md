# state.ts (`verdictName`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `Verdict` (`0 \| 1 \| 2`) | unbounded `Int`; `pre` restricts both verdicts to `0..2` | exact |
| returned names `'pass' \| 'warn' \| 'fail'` | the integers 10, 11 and 12, one per distinct string | exact: callers only print the name or compare it with these literals |
| `verdict === PASS ? 'pass' : verdict === WARN ? 'warn' : 'fail'` | `WHEN (verdict == 0) RETURN 10 ;; WHEN (verdict == 1) RETURN 11 ;; RETURN 12` | exact, including outside `0..2`, where both give `'fail'` |
| no entry point | harness `main`: `a = verdictName(x)`, `b = verdictName(y)` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `x` and `y` in `0..2` | Assumes: "each verdict is 0 (pass), 1 (warn) or 2 (fail)"; the `Verdict` type |
| `post`: 0 is named `'pass'`, 1 `'warn'` and 2 `'fail'`, for both calls (`Named`) | rule: "Each verdict has a name of its own" (pattern `total`); the rule's scenario, "the verdicts 0, 1 and 2 are named "pass", "warn" and "fail"" |
| `post`: `x ≠ y → a ≠ b` | rule: no two verdicts share a name |
| checks: `(0, 1) ↦ (10, 11)`, `(2, 2) ↦ (12, 12)`, `(1, 2) ↦ (11, 12)`; `post` rejects two verdicts named alike and a wrong name | the rule's scenario, and one plausible wrong output per conjunct |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, the spec, the interpreter checks and the
native-run check compiled, and before the first proof attempt:

frozen: 85731633830ce97d0c0b867de13c3162c16d5c6b75dbf4b0d576650f03c79f6a

Taken again after the first proof compiled: `breeze_check.py` refused the `Decidable` instance for
`Named`, which stood in the Specification section (no `instance` in the frozen region). It moved,
unchanged, to the checks section; `prog`, `spec` and `Named` did not change.

frozen: 3db49f48bd27858ab6f5403c559654d2295b681d445a0e61c1215111515ed429
