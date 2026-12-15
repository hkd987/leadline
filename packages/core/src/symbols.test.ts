import { describe, expect, it } from 'vitest';
import type { Declaration } from './symbols.ts';
import { callClosure, matchSymbol, parseSymbolRef } from './symbols.ts';

describe('parseSymbolRef', () => {
  it.each([
    ['calculateFee', { path: ['calculateFee'] }],
    ['fee.calculateFee', { path: ['fee', 'calculateFee'] }],
    ['Fee.calculate(long)', { path: ['Fee', 'calculate'], signature: ['long'] }],
    ['Fee.calculate(long, List<Integer>)', { path: ['Fee', 'calculate'], signature: ['long', 'List<Integer>'] }],
    ['Fee.calculate()', { path: ['Fee', 'calculate'], signature: [] }],
    ['calculate_fee', { path: ['calculate_fee'] }],
  ])('parses %s', (text, expected) => {
    expect(parseSymbolRef(text)).toEqual({ ok: true, value: expected });
  });

  it.each(['', 'a..b', '1abc', 'a(b', 'a)(b)', '(long)'])('rejects %j', (text) => {
    expect(parseSymbolRef(text).ok).toBe(false);
  });
});

const decl = (id: string, qualifiedPath: string[], parameterTypes: string[] = []): Declaration => ({ id, qualifiedPath, parameterTypes });

describe('matchSymbol', () => {
  const declarations = [
    decl('a.ts#calculateFee', ['src', 'domain', 'a', 'calculateFee']),
    decl('Fee.java#calculate(long)', ['domain', 'Fee', 'calculate'], ['long']),
    decl('Fee.java#calculate(int)', ['domain', 'Fee', 'calculate'], ['int']),
  ];

  it('matches a bare name', () => {
    expect(matchSymbol({ path: ['calculateFee'] }, declarations)).toEqual({ ok: true, value: declarations[0] });
  });

  it('matches a qualified name and a signature', () => {
    expect(matchSymbol({ path: ['Fee', 'calculate'], signature: ['int'] }, declarations)).toEqual({ ok: true, value: declarations[2] });
  });

  it('reports an ambiguous name with sorted candidates', () => {
    expect(matchSymbol({ path: ['calculate'] }, declarations)).toEqual({
      ok: false,
      error: { kind: 'ambiguous', candidates: ['Fee.java#calculate(int)', 'Fee.java#calculate(long)'] },
    });
  });

  it('reports no match, including a path longer than any declaration', () => {
    expect(matchSymbol({ path: ['nope'] }, declarations)).toEqual({ ok: false, error: { kind: 'none' } });
    expect(matchSymbol({ path: ['x', 'src', 'domain', 'a', 'calculateFee'] }, declarations)).toEqual({ ok: false, error: { kind: 'none' } });
    expect(matchSymbol({ path: ['calculate'], signature: ['long', 'int'] }, declarations)).toEqual({ ok: false, error: { kind: 'none' } });
  });
});

describe('callClosure', () => {
  it('collects transitive callees once, sorted, and survives cycles', () => {
    const calls = new Map([
      ['f', ['g', 'h']],
      ['g', ['h', 'f']],
      ['h', []],
    ]);
    expect(callClosure(['f'], calls)).toEqual(['f', 'g', 'h']);
  });

  it('includes roots with no call information', () => {
    expect(callClosure(['z', 'y'], new Map())).toEqual(['y', 'z']);
  });
});
