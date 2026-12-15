import { describe, expect, it } from 'vitest';
import type { ParsedFeature, ParsedRule } from './gherkin.ts';
import { readRules, ruleHashInput, ruleKey } from './gherkin.ts';

const tag = (name: string, line = 1) => ({ name, line });

function rule(overrides: Partial<ParsedRule> = {}): ParsedRule {
  return {
    name: 'Fee is never negative and never exceeds the cap',
    line: 4,
    tags: [tag('@proves:calculateFee'), tag('@pattern:bounds')],
    description: '  Assumes: balance is zero or greater',
    scenarios: [{ name: 'Large  balance', line: 7 }],
    ...overrides,
  };
}

function feature(rules: readonly ParsedRule[], tags: ParsedFeature['tags'] = []): ParsedFeature {
  return { file: 'features/fee.feature', tags, rules };
}

describe('readRules', () => {
  it('reads a tagged rule', () => {
    const { rules, problems } = readRules([feature([rule()])]);
    expect(problems).toEqual([]);
    expect(rules).toEqual([
      {
        symbol: 'calculateFee',
        alsoProves: [],
        ruleId: 'fee-never-negative-never-exceeds-cap',
        pattern: 'bounds',
        text: 'Fee is never negative and never exceeds the cap',
        assumes: ['balance is zero or greater'],
        scenarios: ['Large balance'],
        location: { file: 'features/fee.feature', line: 4 },
      },
    ]);
  });

  it('skips rules with no @proves tag', () => {
    expect(readRules([feature([rule({ tags: [tag('@pattern:bounds')] })])])).toEqual({ rules: [], problems: [] });
  });

  it('falls back to a feature-level @proves tag', () => {
    const { rules } = readRules([feature([rule({ tags: [tag('@pattern:bounds')] })], [tag('@proves:feeFor')])]);
    expect(rules.map((r) => r.symbol)).toEqual(['feeFor']);
  });

  it('keeps further @proves symbols and honours @id', () => {
    const tags = [tag('@proves:encodeEntry'), tag('@proves:decodeEntry'), tag('@pattern:round-trip'), tag('@id:entry-round-trip')];
    const { rules } = readRules([feature([rule({ tags })])]);
    expect(rules[0]).toMatchObject({ symbol: 'encodeEntry', alsoProves: ['decodeEntry'], ruleId: 'entry-round-trip' });
  });

  it('warns when there is no Assumes: line', () => {
    const { rules, problems } = readRules([feature([rule({ description: '' })])]);
    expect(rules).toHaveLength(1);
    expect(problems).toEqual([expect.objectContaining({ severity: 'warning', code: 'no-assumes' })]);
  });

  it.each([
    ['missing-pattern', [tag('@proves:f')]],
    ['several-patterns', [tag('@proves:f'), tag('@pattern:bounds'), tag('@pattern:total')]],
    ['unknown-pattern', [tag('@proves:f'), tag('@pattern:magic')]],
    ['several-ids', [tag('@proves:f'), tag('@pattern:total'), tag('@id:a'), tag('@id:b')]],
    ['bad-id', [tag('@proves:f'), tag('@pattern:total'), tag('@id:Not_OK')]],
    ['empty-proves', [tag('@proves:'), tag('@pattern:total')]],
  ])('reports %s and drops the rule', (code, tags) => {
    const { rules, problems } = readRules([feature([rule({ tags })])]);
    expect(rules).toEqual([]);
    expect(problems.map((p) => p.code)).toContain(code);
  });

  it('reports an empty rule statement', () => {
    const { problems } = readRules([feature([rule({ name: '   ' })])]);
    expect(problems.map((p) => p.code)).toContain('empty-rule');
  });

  it('reports a duplicate rule id for the same symbol and keeps the first', () => {
    const { rules, problems } = readRules([feature([rule(), rule({ line: 20 })])]);
    expect(rules).toHaveLength(1);
    expect(problems).toEqual([expect.objectContaining({ code: 'duplicate-rule', location: { file: 'features/fee.feature', line: 20 } })]);
  });
});

describe('ruleKey and ruleHashInput', () => {
  it('pairs by symbol and rule id', () => {
    expect(ruleKey({ symbol: 'f', ruleId: 'r' })).toBe('f#r');
  });

  it('covers everything that changes the claim', () => {
    const [read] = readRules([feature([rule()])]).rules;
    expect(read).toBeDefined();
    if (read !== undefined) {
      expect(ruleHashInput(read)).toBe(
        'pattern: bounds\nproves: calculateFee\nrule: Fee is never negative and never exceeds the cap\nassumes: balance is zero or greater',
      );
    }
  });
});
