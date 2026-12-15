# From a rule pattern to a Breeze specification

Each Leadline rule carries one `@pattern:` tag. The pattern fixes the shape of Breeze's `pre` and
`post`; the rule text and its `Assumes:` lines fill in the details. `Assumes:` lines become conjuncts of
`pre` (the lawful caller domain) and nothing else: a precondition the rule does not state is an
under-approximation, and must appear in `LEDGER.md` and in the report.

Breeze proves one entry procedure, `main`, which reads its inputs from global scalars and arrays and
writes results to globals. Several of the patterns compare two calls; encode both calls in `main`.

| Pattern | Rule shape | `main` | `post` |
|---|---|---|---|
| `bounds` | The result of `f` stays within limits | `r := f(x)` | `lo(x) <= r <= hi(x)`, and no fault |
| `conservation` | A quantity is preserved: totals, counts, lengths | `r := f(xs)` | `measure(r) = measure(xs)`, such as a sum of counts equal to the input length |
| `round-trip` | Decoding what was encoded gives back the original | `e := encode(x); y := decode(e)` | `y = x`, field by field, for every `x` in `pre` |
| `idempotent` | Applying `f` twice equals applying it once | `a := f(x); b := f(a)` | `b = a` |
| `monotonic` | A larger input never gives a smaller output | `a := f(x); b := f(y)` with `x <= y` in `pre` | `a <= b` (or `>=` for a decreasing rule) |
| `total` | `f` is defined for every lawful input | `r := f(x)` | no fault, and `r` is one of the allowed results |

Notes:

- **Totality and faults.** Every Breeze `Holds` proof already excludes faults for the admitted entry
  states, so a `total` rule's `post` mostly states which results are allowed. Termination is never
  part of the claim: say so in the report.
- **Two calls in one `main`.** For `idempotent`, `monotonic` and `round-trip`, the second call must see
  exactly the state the source would give it. If `f` writes globals, the ledger must show the second
  call starts from the same state as the source's second call.
- **Several functions.** A rule tagged `@proves:encode @proves:decode` is evidence for both functions.
  Record it once: its evidence lives under the first symbol, and a change to either function makes it
  stale.
- **Collections.** Lists become a global array plus a length global. State the length range in `pre`
  only when an `Assumes:` line or the source type gives it; a capacity the encoding adds is an
  under-approximation.
- **Strings, floats, maps and objects** have no direct counterpart in the while language. Encode the
  part the rule is about (an integer field, a length, a tag) and record the rest as a havoc with an
  evidenced frame, or mark the construct `divergent` and report the proof as limited. When the rule's
  meaning depends on the part that cannot be encoded, stop and record the run as inconclusive.
- **Check the spec before proving.** Breeze requires compile-time checks that `post` accepts an expected
  output and rejects a plausible wrong one. Take both from the rule's scenarios when you can.
