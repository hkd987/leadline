# Ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `value: T`, `error: E`: any values | one integer per distinct value, `value` and `error` | exact: the functions only store the reference, so identity is all that is used |
| object literal `{ ok: true, value }` returned by `ok` | fresh globals `a.ok`, `a.hasValue`, `a.value`, `a.hasError` | exact |
| object literal `{ ok: false, error }` returned by `err` | fresh globals `b.ok`, `b.hasError`, `b.error`, `b.hasValue` | exact |
| `ok: true` / `ok: false` | 1 / 0 | exact |
| an object's own keys | presence flags `hasValue`, `hasError`: 1 when the literal names the key | exact: a literal has exactly the keys it names, whatever their values |
| two separate functions, neither calling the other | two straight-line commands, `okBody` then `errBody`, in the harness `main` | exact: they share no state |
| no entry point | harness `main` from two global inputs | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: none | Assumes: "the value and the error are any values" |
| `post`: `a.ok = 1`, `a.value = value`, `a.hasValue = 1` | rule: "A result keeps the value … it wraps"; the return type `{ ok: true; value: T }` |
| `post`: `a.hasError = 0` | the literal `{ ok: true, value }`: a success carries no error |
| `post`: `b.ok = 0`, `b.error = error`, `b.hasError = 1` | rule: "A result keeps the … error it wraps"; the return type `{ ok: false; error: E }` |
| `post`: `b.hasValue = 0` | the literal `{ ok: false, error }`: a failure carries no value |
| no fault | pattern `round-trip`: wrapping always succeeds |
| checks: 42 kept as a success, 7 ("no such file") kept as a failure | the rule's two scenarios |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, specification and interpreter checks
compiled and before the first proof attempt:

frozen: 3364ab5792aa6fa50fe0a90ba57c000ed007b39dce366be4ad4133c98b06b94e
