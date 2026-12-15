import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { sampleEntry } from './fixtures.test-support.ts';
import type { Rule } from './model.ts';
import { MODES } from './model.ts';
import type { Hashes, Observation, Verdict } from './state.ts';
import { assess, classifyEntry, evaluatePolicy, FAIL, PASS, STATES, staleReasons, summarize, verdictFor, verdictName, WARN } from './state.ts';

const hashes: Hashes = { sourceHash: 'sha256:aa', ruleHash: 'sha256:bb' };

describe('classifyEntry', () => {
  const entry = sampleEntry();
  it.each<[string, Observation, string]>([
    ['orphan', { kind: 'orphan', entry }, 'orphaned'],
    ['unresolved symbol', { kind: 'rule', current: undefined, entry, recheck: 'passed' }, 'unresolved'],
    ['no evidence', { kind: 'rule', current: hashes, entry: undefined, recheck: 'not-run' }, 'missing'],
    ['source changed', { kind: 'rule', current: { ...hashes, sourceHash: 'x' }, entry, recheck: 'failed' }, 'stale'],
    ['rule changed', { kind: 'rule', current: { ...hashes, ruleHash: 'x' }, entry, recheck: 'passed' }, 'stale'],
    ['re-check failed', { kind: 'rule', current: hashes, entry, recheck: 'failed' }, 'recheck-failed'],
    ['proved', { kind: 'rule', current: hashes, entry, recheck: 'passed' }, 'proved'],
    ['proved, not re-checked', { kind: 'rule', current: hashes, entry, recheck: 'not-run' }, 'proved'],
    ['refuted', { kind: 'rule', current: hashes, entry: sampleEntry({ result: 'refuted' }), recheck: 'passed' }, 'refuted'],
    ['inconclusive', { kind: 'rule', current: hashes, entry: sampleEntry({ result: 'inconclusive' }), recheck: 'not-run' }, 'inconclusive'],
  ])('%s', (_name, observation, state) => {
    expect(classifyEntry(observation)).toBe(state);
  });
});

describe('staleReasons', () => {
  it('names each changed side', () => {
    expect(staleReasons(sampleEntry(), { sourceHash: 'x', ruleHash: 'y' })).toEqual([
      'the function or a function it calls changed',
      'the rule or its Assumes: lines changed',
    ]);
    expect(staleReasons(sampleEntry(), hashes)).toEqual([]);
  });
});

const rule = (symbol: string, ruleId: string): Rule => ({
  symbol, ruleId, alsoProves: [], pattern: 'total', text: ruleId, assumes: [], scenarios: [], location: { file: 'f', line: 1 },
});

describe('assess', () => {
  it('pairs rules with evidence, reports orphans, and sorts by key', () => {
    const result = assess({
      rules: [rule('g', 'r'), rule('f', 'r'), rule('h', 'r')],
      current: new Map([['f#r', hashes], ['g#r', { ...hashes, ruleHash: 'new' }]]),
      entries: [sampleEntry({ symbol: 'f', ruleId: 'r' }), sampleEntry({ symbol: 'g', ruleId: 'r' }), sampleEntry({ symbol: 'old', ruleId: 'r' })],
      rechecks: new Map([['f#r', 'passed']]),
    });
    expect(result.map((a) => [a.key, a.state, a.reasons])).toEqual([
      ['f#r', 'proved', []],
      ['g#r', 'stale', ['the rule or its Assumes: lines changed']],
      ['h#r', 'unresolved', []],
      ['old#r', 'orphaned', ['no rule with this symbol and rule id exists']],
    ]);
    expect(result[2]).not.toHaveProperty('entry');
  });

  it('handles equal keys when sorting', () => {
    expect(assess({ rules: [rule('a', 'r'), rule('a', 'r')], current: new Map(), entries: [], rechecks: new Map() })).toHaveLength(2);
  });
});

describe('verdictFor', () => {
  it.each(STATES.flatMap((state) => MODES.flatMap((mode) => [true, false].map((signed) => [state, mode, signed] as const))))(
    '%s in %s mode (signed off: %s) yields one verdict',
    (state, mode, signed) => {
      expect([PASS, WARN, FAIL]).toContain(verdictFor(state, mode, signed));
    },
  );

  it('follows the spec table', () => {
    const table = STATES.map((s) => [s, verdictName(verdictFor(s, 'advisory', false)), verdictName(verdictFor(s, 'enforced', false))]);
    expect(table).toEqual([
      ['proved', 'pass', 'pass'],
      ['stale', 'warn', 'fail'],
      ['missing', 'warn', 'fail'],
      ['refuted', 'fail', 'fail'],
      ['inconclusive', 'warn', 'fail'],
      ['recheck-failed', 'fail', 'fail'],
      ['orphaned', 'warn', 'fail'],
      ['unresolved', 'fail', 'fail'],
    ]);
    expect(verdictFor('inconclusive', 'enforced', true)).toBe(WARN);
  });
});

describe('evaluatePolicy', () => {
  const verdict = fc.constantFrom<Verdict>(PASS, WARN, FAIL);

  it('passes when empty and takes the worst verdict', () => {
    expect(evaluatePolicy([])).toBe(PASS);
    expect(evaluatePolicy([PASS, WARN, PASS])).toBe(WARN);
    expect(evaluatePolicy([WARN, FAIL, PASS])).toBe(FAIL);
  });

  it('is monotonic: adding a failing verdict never turns a failing check into a pass', () => {
    fc.assert(fc.property(fc.array(verdict), fc.nat(), (verdicts, at) => {
      const i = verdicts.length === 0 ? 0 : at % (verdicts.length + 1);
      const more = [...verdicts.slice(0, i), FAIL, ...verdicts.slice(i)];
      expect(evaluatePolicy(more)).toBeGreaterThanOrEqual(evaluatePolicy(verdicts));
      expect(evaluatePolicy(more)).toBe(FAIL);
    }));
  });
});

describe('summarize', () => {
  it('counts per state, and the counts sum to the total', () => {
    fc.assert(fc.property(fc.array(fc.constantFrom(...STATES)), (states) => {
      const summary = summarize(states);
      expect(STATES.reduce((sum, s) => sum + summary[s], 0)).toBe(states.length);
      expect(summary.total).toBe(states.length);
    }));
    expect(summarize(['proved', 'stale', 'proved'])).toMatchObject({ proved: 2, stale: 1, missing: 0, total: 3 });
  });
});
