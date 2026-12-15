# symbols.ts (`parseSymbolRef`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `text: string` | global array `t` of its `n` UTF-16 code units, each in `0..65535` (`pre`) | exact: Assumes "the reference is any string", and a JavaScript string is a sequence of code units, lone surrogates included |
| `/^([^()]+?)(?:\(([^()]*)\))?$/u.exec(text)` and `head === undefined` | `p` is the first code unit 40 or 41, or `n`; the global `m` is 1 when `p = n > 0`, or when `p > 0`, `t[p] = 40`, `t[n-1] = 41` and no 40 or 41 lies in `t[p+1..n-1)`, and 0 otherwise (`err`) | exact: with `u`, `[^()]` is any code point but `(` and `)`, and 40 and 41 are never half of a surrogate pair; `$` without the `m` flag is only the end of the text; the native-run check compares `m` on every input (`err match`) |
| `match[1]`, the head | `t[0..p)` | exact: a lazy head shorter than `p` would be followed by a code unit that is neither `(` nor the end, and the head holds no parenthesis, so it cannot pass `p` |
| `head.split('.')` | `np` parts, part `k` being `t[ps[k]..pe[k])`, cut at every code unit 46 of `t[0..p)`, in order; `ps` and `pe` have `n + 1` slots | exact: a one-code-unit separator, and a head of `p ≤ n` code units has at most `n + 1` parts |
| `/^[\p{L}_$][\p{L}\p{N}_$]*$/u.test(part)` on an empty part | fails | exact: the regex needs one code point |
| the same test on a non-empty part | `HAVOC "h"`: the part passes when `h ≠ 0` | over: either verdict is allowed for every non-empty part, whatever `\p{L}` and `\p{N}` answer; the rule holds for every answer. The native-run check feeds the source regex's verdicts to `h` |
| `path.some((p) => !test(p))` | a loop over the parts in order that stops at the first failure (`bad := 1`) | exact: the test has no effects, so stopping early only skips work |
| `return ok({ path })` and `ok({ path, signature })` | `res := 1`, with the parts in `ps`, `pe`, `np` | exact for the kind and the path; the signature (`match[2]` split at `,` with white space removed) is not encoded, and the rule does not read it |
| `return err(...)` (both) | `res := 0` | under: the message is a template literal holding the whole text, and building it throws `RangeError: Invalid string length` when the text is within 84 code units of V8's maximum string length, 536 870 888 (Node 22: a text of that length ending in `(` threw). The encoding returns `err` there. The retained domain is texts of at most 536 870 804 code units; on the others the function throws instead of returning `err`, and never returns a parsed reference that breaks the rule (the `ok` path at the maximum length returned `ok`, measured) |
| memory | not modelled | exact as for every ledger here: running out of heap is a fatal error of Node, not a result |
| no entry point | harness `main` is the body of `parseSymbolRef` | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `n` at least 0, every code unit in `0..65535` | Assumes "the reference is any string": every string gives such an array |
| `Clean σ a b`: no `.` (46), `(` (40) or `)` (41) in `t[a..b)` | rule: "holds no dot or parenthesis" |
| `post` (when `res = 1`): at least one part | a parsed reference has a path; `split` gives at least one part |
| `post`: every part has `0 ≤ ps[k] < pe[k] ≤ n` | rule: "each part ... is non-empty"; the part lies in the text |
| `post`: every part is `Clean` | rule: "holds no dot or parenthesis" |
| `post`: the first part starts at 0, each next one starts just after a `.` that ends the one before, and the last ends at the end of the text or at a `(` | that the parts are the dotted pieces of the text before its signature, so the rule is about the parts the function returns, not about other spans |
| checks: the scenario (`Fees.lateFee(int, int)` gives `Fees` and `lateFee`), the same with an identifier test failing, `a..b`, the empty text, `(a)`, `a(b)c`, `a(b(c))`, `a)b`, `f()`, `a.b.c`; `post` accepts the scenario's parts and rejects a part holding the dot, a part running into the signature, and an empty part | the rule's scenario, and one case per branch of the regex |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, the specification, the interpreter
checks and the native-run check compiled, and before the first proof attempt:

frozen: e574920b798109b35e51391e16073b29a5577d553ddfde51342a1ffdbe382c84
