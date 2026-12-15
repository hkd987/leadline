# Input

## Function under test

`export function adapterImport(language: Language, file: string, specifier: string, inDomain:
(path: string) => boolean): string | undefined` in `packages/core/src/lint.ts` of the Leadline
repository, revision `482abda` (file SHA-256
`a33d3e2fe01e69ce307d0f4a4e010f97f2933ad64a4ebb2d11b20992714cd633`), copied unchanged as
`lint.ts`. It calls `resolveRelative` and `pythonRelative` (same file), the callback `inDomain`,
and `Set.prototype.has`, `String.prototype.startsWith`, `split`, `join` and `RegExp.prototype.test`.

```ts
/**
 * Why an import ties a function to I/O or an adapter, or undefined if it does not. `inDomain`
 * says whether a project file is inside the domain globs.
 */
export function adapterImport(language: Language, file: string, specifier: string, inDomain: (path: string) => boolean): string | undefined {
  switch (language) {
    case 'typescript': {
      if (specifier.startsWith('.')) {
        const target = resolveRelative(file, specifier);
        const withExtension = /\.[cm]?[jt]sx?$/u.test(target) ? target : `${target}.ts`;
        return inDomain(withExtension) ? undefined : `imports ${specifier}, which is outside the domain globs`;
      }
      return TS_IO.has(specifier) || TS_IO_PREFIXES.some((p) => specifier.startsWith(p)) ? `imports ${specifier}, an I/O module` : undefined;
    }
    case 'python': {
      if (specifier.startsWith('.')) {
        return inDomain(pythonRelative(file, specifier)) ? undefined : `imports ${specifier}, which is outside the domain globs`;
      }
      const top = specifier.split('.', 1).join('');
      return PY_IO.has(top) ? `imports ${specifier}, an I/O module` : undefined;
    }
    case 'java':
      return JAVA_IO_PREFIXES.some((p) => specifier.startsWith(p)) ? `imports ${specifier}, an I/O module` : undefined;
  }
}
```

`Language` is `'typescript' | 'java' | 'python'` (`packages/core/src/model.ts`). `TS_IO`,
`TS_IO_PREFIXES`, `PY_IO` and `JAVA_IO_PREFIXES` are constant sets and lists of module names at
the top of `lint.ts`; `resolveRelative` and `pythonRelative` compute the path of the file a
relative import names.

## The rule (Leadline, `features/core/lint.feature`)

```gherkin
@proves:adapterImport @pattern:total
Rule: A relative import is flagged exactly when its file is outside the domain globs
  Assumes: a relative import starts with a dot, and Java imports never do
  Assumes: the domain globs say yes or no for each path
```

Pattern `total`: the function answers for every input its precondition admits; here, which
relative imports are flagged.

## Informal specification, one sentence at a time

1. Doc comment: why an import ties a function to I/O or an adapter, or undefined if it does not;
   `inDomain` says whether a project file is inside the domain globs.
2. Rule: a relative import is flagged exactly when its file is outside the domain globs.
3. Assumes: a relative import starts with a dot, and Java imports never do.
4. Assumes: the domain globs say yes or no for each path.

## Tests

The rule's scenario (`features/step_definitions/lint.steps.ts`), with the domain the folder
`src/domain`, and the unit tests' relative cases (`packages/core/src/lint.test.ts`):

| language | file | specifier | expected |
|---|---|---|---|
| typescript | `src/domain/fee.ts` | `./money` | not flagged |
| typescript | `src/domain/fee.ts` | `../adapters/db` | flagged |
| typescript | `src/domain/fee.ts` | `../adapters/db.ts` | `imports ../adapters/db.ts, which is outside the domain globs` |
| python | `src/domain/fee.py` | `..adapters.db` | `imports ..adapters.db, which is outside the domain globs` |
| python | `src/domain/fee.py` | `.` | undefined |

## Inputs and outputs

- Input: a language, the importing file, the import's specifier and the domain callback.
- Output: a reason string, or `undefined`.

## What the source leaves unspecified

- Which path `inDomain` is asked about for a relative import: `resolveRelative` with a `.ts`
  extension added unless the path ends in a script extension (TypeScript), `pythonRelative`
  (Python). The rule takes "its file" to be that path; this run does not model it.
- A Java specifier starting with a dot: Java has no relative imports, and the code checks only the
  I/O prefixes. The second `Assumes:` line excludes it.
