import { describe, expect, it } from 'vitest';
import { evidencePath, parseRunName, runName, symbolDir } from './paths.ts';
import { ok, err } from './result.ts';

describe('paths', () => {
  it('makes symbols safe as directory names', () => {
    expect(symbolDir('Fee.calculate(long,int)')).toBe('Fee.calculate_long_int_');
    expect(evidencePath('calculateFee', 'fee-never-negative')).toBe('.leadline/evidence/calculateFee/fee-never-negative');
  });

  it('round-trips run names', () => {
    expect(parseRunName(runName('Fee.calculate(long)', 'cap-holds'))).toEqual({ symbolDir: 'Fee.calculate_long_', ruleId: 'cap-holds' });
    expect(parseRunName(runName('a--b', 'c'))).toEqual({ symbolDir: 'a--b', ruleId: 'c' });
  });

  it.each(['plain', '--rule', 'symbol--'])('rejects %j', (name) => {
    expect(parseRunName(name)).toBeUndefined();
  });
});

describe('result', () => {
  it('builds both variants', () => {
    expect(ok(1)).toEqual({ ok: true, value: 1 });
    expect(err('e')).toEqual({ ok: false, error: 'e' });
  });
});
