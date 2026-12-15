import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { decodeEntry, encodeEntry } from './entry.ts';
import { sampleEntry } from './fixtures.test-support.ts';
import type { Entry } from './model.ts';
import { LANES, LANGUAGES, PATTERNS, RESULTS } from './model.ts';

const text = fc.string({ minLength: 1 });
const entryArb: fc.Arbitrary<Entry> = fc
  .record(
    {
      symbol: text, language: fc.constantFrom(...LANGUAGES), file: text, ruleId: text, rule: text,
      pattern: fc.constantFrom(...PATTERNS), sourceHash: text, ruleHash: text, result: fc.constantFrom(...RESULTS),
      outcome: text, lane: fc.constantFrom(...LANES), theorem: text, codeProofCommit: text, leanToolchain: text,
      evidencePath: text, recordedAt: text, durationSeconds: fc.double({ min: 0, max: 1e6, noNaN: true }),
      counterexample: fc.record({ inputs: text, regressionTest: text }, { requiredKeys: ['inputs'] }),
      signOff: fc.record({ reviewer: text, note: text }, { requiredKeys: ['reviewer'] }),
    },
    {
      requiredKeys: [
        'symbol', 'language', 'file', 'ruleId', 'rule', 'pattern', 'sourceHash', 'ruleHash', 'result', 'outcome', 'lane',
        'codeProofCommit', 'leanToolchain', 'evidencePath', 'recordedAt',
      ],
    },
  )
  .map((fields) => ({ schemaVersion: 1 as const, ...fields }));

describe('encodeEntry / decodeEntry', () => {
  it('round-trips every valid entry', () => {
    fc.assert(fc.property(entryArb, (entry) => {
      expect(decodeEntry(encodeEntry(entry))).toEqual({ ok: true, value: entry });
    }));
  });

  it('round-trips through JSON text', () => {
    const entry = sampleEntry({ counterexample: { inputs: 'f(-1)' }, signOff: { reviewer: 'sam' }, durationSeconds: 12 });
    expect(decodeEntry(JSON.parse(JSON.stringify(encodeEntry(entry))))).toEqual({ ok: true, value: entry });
  });

  it('writes keys in a fixed order', () => {
    const full = sampleEntry({ counterexample: { inputs: 'x', regressionTest: 't' }, signOff: { reviewer: 'r', note: 'n' }, durationSeconds: 1 });
    expect(Object.keys(encodeEntry(full))).toEqual([
      'schemaVersion', 'symbol', 'language', 'file', 'ruleId', 'rule', 'pattern', 'sourceHash', 'ruleHash', 'result', 'outcome',
      'counterexample', 'lane', 'theorem', 'codeProofCommit', 'leanToolchain', 'evidencePath', 'recordedAt', 'durationSeconds', 'signOff',
    ]);
  });

  it('rejects non-objects', () => {
    expect(decodeEntry([])).toEqual({ ok: false, error: ['entry must be a JSON object'] });
    expect(decodeEntry(null).ok).toBe(false);
  });

  it('rejects a newer schema with an upgrade hint', () => {
    expect(decodeEntry({ ...encodeEntry(sampleEntry()), schemaVersion: 2 })).toEqual({
      ok: false,
      error: ['schemaVersion 2 is newer than this Leadline supports (1); upgrade Leadline'],
    });
  });

  it('lists every invalid and unknown field', () => {
    const bad = { ...encodeEntry(sampleEntry()), schemaVersion: 0, language: 'cobol', durationSeconds: -1, extra: true, file: '' };
    const result = decodeEntry(bad);
    expect(result).toEqual({
      ok: false,
      error: [
        'extra: is not a known field',
        'schemaVersion: must be 1',
        'language: must be one of: typescript, java, python',
        'file: must be a non-empty string',
        'durationSeconds: must be a number of at least 0',
      ],
    });
  });

  it('reports missing required fields', () => {
    const { symbol: _s, ...rest } = encodeEntry(sampleEntry());
    expect(decodeEntry(rest)).toEqual({ ok: false, error: ['symbol: is required'] });
  });

  it('validates nested objects', () => {
    const base = encodeEntry(sampleEntry());
    expect(decodeEntry({ ...base, counterexample: { regressionTest: 1 } })).toEqual({
      ok: false,
      error: ['counterexample.inputs: is required', 'counterexample.regressionTest: must be a non-empty string'],
    });
    expect(decodeEntry({ ...base, signOff: { reviewer: 'a', when: 'now' } })).toEqual({
      ok: false,
      error: ['signOff.when: is not a known field'],
    });
    expect(decodeEntry({ ...base, signOff: 'yes' })).toEqual({ ok: false, error: ['signOff: must be an object'] });
  });
});
