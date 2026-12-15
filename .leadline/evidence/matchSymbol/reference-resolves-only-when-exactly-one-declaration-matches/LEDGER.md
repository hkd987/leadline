# symbols.ts (`matchSymbol`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| the strings of `qualifiedPath`, `parameterTypes`, `ref.path` and `ref.signature` | one integer code per distinct string; `===` is `==?` on codes | exact: Assumes "declaration paths and parameter types are compared as opaque strings", and the function does nothing with them but `===` |
| `declarations: readonly D[]` | `nd` declarations as a table of slices: declaration `d`'s `qualifiedPath` is `dp[doff[d]..doff[d+1])`, its `parameterTypes` `dt[toff[d]..toff[d+1])` | exact |
| `ref.path`, `ref.signature` | `rp` (length `rn`); `hasSig` 1 when `signature` is defined, with `rs` (length `sn`), else 0 | exact |
| a declaration `D` (an object), and `id` | its index `d`; `id` is not encoded | exact for the kind of the result and the declaration it resolves to: `id` is read only for the candidates (below) |
| `endsWith(full, suffix)` | procedure `ends d`: 0 when `rn` exceeds the path's length; otherwise a loop comparing `dp[doff[d+1] - rn + i]` with `rp[i]` | exact: `full[offset + i]` with `offset = full.length - suffix.length` is `dp[doff[d] + offset + i]`, which is that element |
| `sameSignature(a, b)` | procedure `same d`: 0 when `sn` differs from the type count, otherwise a loop comparing `rs[i]` with `dt[toff[d] + i]` | exact |
| `suffix.every(...)`, `a.every(...)` | `WHILE (k < len && ok == 1)`, `ok := 0` at the first difference | exact: the arrays have no holes and the callbacks have no effects, so `every` is the first difference or `true` |
| `declarations.filter((d) => endsWith(...) && (ref.signature === undefined \|\| sameSignature(...)))` | loop of `main` over `i`; `same` is called only when `ends` gave 1 and `hasSig = 1` | exact: the order of `&&` and `\|\|` |
| `matches` | its length `cnt` and its first element `first` | exact: the function reads `matches[0]` and `matches.length`, and the candidates (below) |
| `only === undefined` | `cnt = 0` | exact: an element of `matches` is a declaration, an object, never `undefined` |
| `return err({ kind: 'none' })`, `err({ kind: 'ambiguous', candidates })`, `ok(only)` | global `kind` 0, 2 and 1; `res := first` for `ok` | exact for the kind and the declaration; the candidate list `matches.map((m) => m.id).sort()` is not encoded, and the rule does not read it |
| no entry point | harness `main` is the body of `matchSymbol` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `nd`, `rn`, `sn` at least 0; each declaration's two slices lie inside `dp` and `dt` | the encoding of the arrays of strings: every list of string lists gives such a table |
| `Matches d`: `Ends d` (the path's last `rn` strings are the reference's path, in order) and, when `hasSig = 1`, `Same d` (the parameter types are the signature, in order) | the doc comments: a reference is `name`, `module.name` or `Class.method(type, ...)`, and a declaration's `qualifiedPath` lists the module path, the enclosing classes and then the name, outermost first |
| `post`, first case: `kind = 1`, `res` is a declaration that matches, and every declaration that matches is `res` | rule: "A reference resolves only when exactly one declaration matches it"; doc comment "Resolves a reference to exactly one declaration" |
| `post`, second case: `kind = 0` and no declaration matches | doc comment "or says why it cannot"; `MatchFailure` `none` |
| `post`, third case: `kind = 2` and two different declarations match | `MatchFailure` `ambiguous` |
| together: `kind = 1` exactly when one declaration matches | the cases exclude each other: none, exactly one, at least two |
| checks: `lateFee` ambiguous, `lateFee(int)` the first declaration, `fee` nothing; `Fees.lateFee(int,int)` the second; a reference longer than every path, and an empty list, nothing; an empty signature only a declaration without parameters; `post` rejects `ok` for an ambiguous reference | the rule's scenario, and one case per branch |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, the specification, the interpreter
checks and the native-run check compiled, and before the first proof attempt:

frozen: 56ba1d53a38a33f662412f4df8e6450332a41441d882d210b7b94f536b30e3c2
