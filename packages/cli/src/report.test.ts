import { describe, expect, it } from 'vitest';
import { columns, compareText, countText, formatProblem, plural } from './report.ts';

describe('report helpers', () => {
  it('formats problems with and without a location', () => {
    expect(formatProblem({ severity: 'error', code: 'x', message: 'm' })).toBe('error x: m');
    expect(formatProblem({ severity: 'warning', code: 'y', message: 'n', location: { file: 'a', line: 2 } })).toBe('a:2: warning y: n');
  });

  it('aligns columns', () => {
    expect(columns([['a', 'bb', 'c'], ['ccc', 'd', 'e']])).toEqual(['a    bb  c', 'ccc  d   e']);
    expect(columns([])).toEqual([]);
  });

  it('counts and pluralizes', () => {
    expect(countText([])).toBe('none');
    expect(countText(['stale', 'proved', 'stale'])).toBe('1 proved, 2 stale');
    expect([plural(1, 'rule'), plural(0, 'rule')]).toEqual(['1 rule', '0 rules']);
    expect(['b', 'a', 'B'].sort(compareText)).toEqual(['B', 'a', 'b']);
  });
});
