import type { Assessment, Entry, State } from '@leadline/core';
import { describe, expect, it } from 'vitest';
import { PROVED_UNDER_ASSUMPTIONS, STATE_TEXT, columns, compareText, countText, detail, formatProblem, plural, underAssumptions } from './report.ts';

/** An assessment in `state`, with evidence whose Breeze outcome is `outcome` when given. */
const assessed = (state: State, outcome?: string): Assessment => ({
  key: 'f#r',
  state,
  reasons: [],
  ...(outcome === undefined ? {} : { entry: { outcome } as Entry }),
});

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
    expect(countText([assessed('stale'), assessed('proved', 'no bug found in the encoding'), assessed('stale')])).toBe('1 proved, 2 stale');
    expect([plural(1, 'rule'), plural(0, 'rule')]).toEqual(['1 rule', '0 rules']);
    expect(['b', 'a', 'B'].sort(compareText)).toEqual(['B', 'a', 'b']);
  });

  it('tells a proof that rests on assumptions from a clean one', () => {
    const under = assessed('proved', 'no bug found in the encoding, under assumptions');
    const clean = assessed('proved', 'no bug found in the encoding');
    expect([under, clean, assessed('proved'), assessed('refuted', 'under assumptions')].map(underAssumptions)).toEqual([true, false, false, false]);
    expect(detail(under)).toBe(PROVED_UNDER_ASSUMPTIONS);
    expect(detail(clean)).toBe(STATE_TEXT.proved);
    expect(countText([under, clean, assessed('missing')])).toBe('2 proved (1 under assumptions), 1 missing');
  });
});
