import fc from 'fast-check';
import { describe, expect, it } from 'vitest';
import { isRuleId, normalizeRuleText, parseAssumes, slugify, unquotedRuleLines } from './text.ts';

describe('normalizeRuleText', () => {
  it('collapses whitespace and trims', () => {
    expect(normalizeRuleText('  Fee   is\tnever\nnegative ')).toBe('Fee is never negative');
  });

  it('composes Unicode to NFC', () => {
    expect(normalizeRuleText('Café')).toBe('Café');
  });

  it('is idempotent', () => {
    fc.assert(fc.property(fc.string({ unit: 'binary' }), (s) => normalizeRuleText(normalizeRuleText(s)) === normalizeRuleText(s)));
  });
});

describe('slugify', () => {
  it('matches the spec example', () => {
    expect(slugify('Fee is never negative and never exceeds the cap')).toBe('fee-never-negative-never-exceeds-cap');
    expect(slugify('A higher balance never produces a lower fee')).toBe('higher-balance-never-produces-lower-fee');
  });

  it('strips accents and punctuation', () => {
    expect(slugify('Café totals: never < 0!')).toBe('cafe-totals-never-0');
  });

  it('keeps filler words when nothing else remains', () => {
    expect(slugify('It is')).toBe('it-is');
  });

  it('falls back to "rule" for text without letters or digits', () => {
    expect(slugify('—')).toBe('rule');
  });

  it('drops filler words around a single real word', () => {
    expect(slugify('It is the cap')).toBe('cap');
    expect(slugify('The total is to be an amount')).toBe('total-amount');
  });

  it('caps the length at a word boundary', () => {
    const slug = slugify('word '.repeat(40));
    expect(slug.length).toBeLessThanOrEqual(64);
    expect(slug.endsWith('-')).toBe(false);
  });

  it('keeps a slug of exactly 64 characters whole, and drops the word that would pass 64', () => {
    // 13 words of four characters and 12 dashes: 64 characters.
    const words = [...Array.from({ length: 12 }, (_, i) => `w${String(i).padStart(3, '0')}`), 'last'];
    expect(slugify(words.join(' '))).toBe(words.join('-'));
    expect(words.join('-')).toHaveLength(64);
    expect(slugify([...words, 'more'].join(' '))).toBe(words.join('-'));
    expect(slugify(`${words.slice(0, 12).join(' ')} lasts`)).toBe(words.slice(0, 12).join('-'));
  });

  it('always yields a valid rule id', () => {
    fc.assert(fc.property(fc.string(), (s) => isRuleId(slugify(s))));
  });
});

describe('isRuleId', () => {
  it('accepts hyphenated lowercase words', () => {
    expect(isRuleId('fee-never-negative')).toBe(true);
  });

  it.each(['', 'Fee', 'a--b', '-a', 'a-', 'a b', 'x'.repeat(65)])('rejects %j', (id) => {
    expect(isRuleId(id)).toBe(false);
  });
});

describe('parseAssumes', () => {
  it('reads Assumes: lines in any case and ignores other lines', () => {
    const description = 'Some prose.\n  Assumes: balance is zero   or greater\r\nassumes:  cap > 0\nAssumes:   \n';
    expect(parseAssumes(description)).toEqual(['balance is zero or greater', 'cap > 0']);
  });

  it('returns nothing for an empty description', () => {
    expect(parseAssumes('')).toEqual([]);
  });
});

describe('unquotedRuleLines', () => {
  const rule = { text: 'Fee never exceeds the cap', assumes: ['balance is zero or greater', 'the cap is positive'] };

  it('finds nothing missing when the text quotes the rule as Gherkin, a quote or a list', () => {
    expect(unquotedRuleLines('```gherkin\nRule: Fee never exceeds the cap\n  Assumes: balance is zero or greater\n  Assumes: the cap is positive\n```', rule)).toEqual([]);
    expect(unquotedRuleLines('> rule:  Fee never   exceeds the cap\r\n> ASSUMES: balance is zero or greater\n- Assumes: the cap is positive', rule)).toEqual([]);
  });

  it('lists each line the text does not quote word for word', () => {
    expect(unquotedRuleLines('Rule: Fee never exceeds the cap\nAssumes: balance is zero', rule)).toEqual([
      'Assumes: balance is zero or greater',
      'Assumes: the cap is positive',
    ]);
    expect(unquotedRuleLines('The fee is capped. Fee never exceeds the cap.', { text: 'Fee never exceeds the cap', assumes: [] })).toEqual([
      'Rule: Fee never exceeds the cap',
    ]);
  });
});
