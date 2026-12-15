# lint.ts (`adapterImport`): ledger

## Approximations

| source | encoding | class |
|---|---|---|
| `language: Language` (`'typescript' \| 'python' \| 'java'`) | argument `lang`, 0, 1 or 2; any other value falls out of the `switch` and returns 0 (`undefined`) | exact |
| `switch (language)` with one `case` per language and no `default` | an `IF` chain on `lang` | exact |
| `specifier.startsWith('.')` | `first == 46`: `first` is the specifier's first UTF-16 code unit, or -1 for the empty string | exact |
| `inDomain(path)`, the domain globs' answer for the path the code asks about | argument `ans`, any yes (1) or no (0), read once on the relative branch; the global `calls` counts the reads | over: the real callback answers for one particular path; any answer is allowed, so the rule is proved whatever the globs say |
| the path asked about: `resolveRelative(file, specifier)` plus `.ts` unless it ends in a script extension (TypeScript), `pythonRelative(file, specifier)` (Python) | not modelled: it reaches the result only through `inDomain`'s answer | over (as the row above; `resolveRelative` has its own rule) |
| `file` | not encoded: it is read only to build that path | over (as above) |
| the I/O checks of a non-relative specifier: `TS_IO.has` or a `TS_IO_PREFIXES` prefix, `PY_IO.has` of the part before the first dot, a `JAVA_IO_PREFIXES` prefix | argument `io`, any yes (1) or no (0) | over: the rule does not concern non-relative imports |
| the returned `string \| undefined` | 0 `undefined`, 1 `imports …, which is outside the domain globs`, 2 `imports …, an I/O module` | exact (projection: the specifier quoted in the message is not encoded) |
| no entry point | harness `main`: `r = adapterImport(lang, first, io, ans)` from the globals | exact |

## Spec

| conjunct | source |
|---|---|
| `pre`: `lang` is 0, 1 or 2 | the `Language` type |
| `pre`: `lang = 2 → first ≠ 46` | Assumes: "a relative import starts with a dot, and Java imports never do" |
| `pre`: `ans` is 0 or 1 | Assumes: "the domain globs say yes or no for each path" (`inDomain` returns a boolean) |
| `pre`: `io` is 0 or 1 | the I/O checks return booleans |
| `post`: when `first = 46`, `r ≠ 0` exactly when `ans = 0` | rule: "A relative import is flagged exactly when its file is outside the domain globs"; a relative import is one that starts with a dot (Assumes) |
| `post`: when `first = 46` and `r ≠ 0`, `r = 1` | the reason given is that the file is outside the domain globs (the rule's "flagged" for that reason) |
| checks: the scenario's `./money` (domain yes) not flagged and `../adapters/db` (domain no) flagged; a Python relative import; I/O and plain modules in each language; a language outside the `switch` | the rule's scenario and one case per other path |

## Frozen

Taken with `breeze-freeze Verify.lean` after the encoding, spec and interpreter checks compiled
and before the first proof attempt:

frozen: 8b3d38867aaf654badd881d35367b5be2c9ce81ffd3821ea1af3df1b26a28a28
