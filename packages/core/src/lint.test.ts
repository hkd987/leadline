import { describe, expect, it } from 'vitest';
import type { FunctionFacts } from './lint.ts';
import { adapterImport, lintFunctions, resolveRelative, unprovedExports } from './lint.ts';
import type { Rule } from './model.ts';

const inDomain = (path: string) => path.startsWith('src/domain/');

describe('resolveRelative', () => {
  it.each([
    ['src/domain/fee.ts', './tiers.ts', 'src/domain/tiers.ts'],
    ['src/domain/fee.ts', '../adapters/db', 'src/adapters/db'],
    ['src/domain/a/fee.ts', '../../x/./y', 'src/x/y'],
    ['fee.ts', '.', ''],
  ])('%s + %s → %s', (from, spec, expected) => {
    expect(resolveRelative(from, spec)).toBe(expected);
  });
});

describe('adapterImport', () => {
  it.each<[FunctionFacts['language'], string, string, string | undefined]>([
    ['typescript', 'src/domain/fee.ts', './tiers.ts', undefined],
    ['typescript', 'src/domain/fee.ts', './tiers', undefined],
    ['typescript', 'src/domain/fee.ts', '../adapters/db.ts', 'imports ../adapters/db.ts, which is outside the domain globs'],
    ['typescript', 'src/domain/fee.ts', 'node:fs', 'imports node:fs, an I/O module'],
    ['typescript', 'src/domain/fee.ts', '@aws-sdk/client-s3', 'imports @aws-sdk/client-s3, an I/O module'],
    ['typescript', 'src/domain/fee.ts', 'pg', 'imports pg, an I/O module'],
    ['typescript', 'src/domain/fee.ts', 'decimal.js', undefined],
    ['python', 'src/domain/fee.py', '.tiers', undefined],
    ['python', 'src/domain/fee.py', '..adapters.db', 'imports ..adapters.db, which is outside the domain globs'],
    ['python', 'src/domain/fee.py', 'requests', 'imports requests, an I/O module'],
    ['python', 'src/domain/fee.py', 'os.path', 'imports os.path, an I/O module'],
    ['python', 'src/domain/fee.py', 'decimal', undefined],
    ['java', 'Fee.java', 'java.io.File', 'imports java.io.File, an I/O module'],
    ['java', 'Fee.java', 'java.math.BigDecimal', undefined],
  ])('%s %s imports %s', (language, file, spec, expected) => {
    expect(adapterImport(language, file, spec, inDomain)).toBe(expected);
  });

  it('treats a bare dot import as the package itself', () => {
    expect(adapterImport('python', 'src/domain/fee.py', '.', inDomain)).toBeUndefined();
  });
});

const rule = (symbol: string, ruleId: string, alsoProves: string[] = []): Rule => ({
  symbol, ruleId, alsoProves, pattern: 'total', text: ruleId, assumes: ['x'], scenarios: [], location: { file: 'f.feature', line: 1 },
});

const facts = (overrides: Partial<FunctionFacts> = {}): FunctionFacts => ({
  id: 'src/domain/fee.ts#f', language: 'typescript', file: 'src/domain/fee.ts', line: 3, isAsync: false, nondeterminism: [], imports: [],
  ...overrides,
});

describe('lintFunctions', () => {
  it('finds nothing for a pure function with enough rules', () => {
    expect(lintFunctions({ rules: [rule('f', 'a')], functions: new Map([['f', facts()]]), minRulesPerFunction: 1, inDomain })).toEqual([]);
  });

  it('flags async functions, clock reads, I/O imports and too few rules, once per symbol', () => {
    const problems = lintFunctions({
      rules: [rule('f', 'a'), rule('g', 'b', ['f']), rule('missing', 'c')],
      functions: new Map([
        ['f', facts({ isAsync: true, nondeterminism: ['Date.now'], imports: ['node:fs', './ok.ts'] })],
        ['g', facts({ id: 'g', line: 9 })],
      ]),
      minRulesPerFunction: 2,
      inDomain,
    });
    expect(problems.map((p) => [p.code, p.message, p.location?.line])).toEqual([
      ['async-function', 'f: is async; v1 proves synchronous functions only', 3],
      ['nondeterministic', 'f: reads Date.now; pass the value in as an argument so the function stays pure', 3],
      ['imports-adapter', 'f: its file imports node:fs, an I/O module; v1 proves pure functions only', 3],
      ['too-few-rules', 'g: has 1 rule; the policy asks for at least 2', 9],
    ]);
  });

  it('pluralizes the rule count', () => {
    const problems = lintFunctions({ rules: [rule('f', 'a'), rule('f', 'b')], functions: new Map([['f', facts()]]), minRulesPerFunction: 3, inDomain });
    expect(problems.map((p) => p.message)).toEqual(['f: has 2 rules; the policy asks for at least 3']);
  });
});

describe('unprovedExports', () => {
  const functions = [
    { id: 'src/domain/fee.ts#calculateFee', file: 'src/domain/fee.ts', line: 2, exported: true },
    { id: 'src/domain/fee.ts#splitEvenly', file: 'src/domain/fee.ts', line: 9, exported: true },
    { id: 'src/domain/fee.ts#helper', file: 'src/domain/fee.ts', line: 14, exported: false },
  ];
  const proved = new Set(['src/domain/fee.ts#calculateFee']);

  it('reports nothing when only tagged functions are in scope', () => {
    expect(unprovedExports('tagged', 'enforced', functions, proved)).toEqual([]);
  });

  it('reports each exported function no rule proves, by mode', () => {
    const message =
      'src/domain/fee.ts#splitEvenly is exported from the domain, but no rule proves it; policy.scope "exported" asks for a rule on each exported function';
    const location = { file: 'src/domain/fee.ts', line: 9 };
    expect(unprovedExports('exported', 'advisory', functions, proved)).toEqual([{ severity: 'warning', code: 'no-rule', message, location }]);
    expect(unprovedExports('exported', 'enforced', functions, proved)).toEqual([{ severity: 'error', code: 'no-rule', message, location }]);
  });
});
