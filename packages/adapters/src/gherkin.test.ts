import { describe, expect, it } from 'vitest';
import { cucumberGherkin } from './gherkin.ts';

describe('cucumberGherkin', () => {
  it('reads rules with tags, descriptions and scenarios', () => {
    const text = `@proves:feeFor
Feature: Advisory fee

  Background:
    Given a client

  Scenario: Outside any rule
    Then nothing

  @proves:calculateFee @pattern:bounds
  Rule: Fee is never negative
    Assumes: balance is zero or greater

    Background:
      Given a fee table

    Scenario: Large balance
      Then the fee is 12,500

  Rule: Plain rule
    Scenario Outline: Many
      Then <x>
      Examples:
        | x |
        | 1 |
`;
    expect(cucumberGherkin.parse('features/fee.feature', text)).toEqual({
      ok: true,
      value: {
        file: 'features/fee.feature',
        tags: [{ name: '@proves:feeFor', line: 1 }],
        rules: [
          {
            name: 'Fee is never negative',
            line: 11,
            tags: [
              { name: '@proves:calculateFee', line: 10 },
              { name: '@pattern:bounds', line: 10 },
            ],
            description: '    Assumes: balance is zero or greater',
            scenarios: [{ name: 'Large balance', line: 17 }],
          },
          { name: 'Plain rule', line: 20, tags: [], description: '', scenarios: [{ name: 'Many', line: 21 }] },
        ],
      },
    });
  });

  it('accepts an empty document', () => {
    expect(cucumberGherkin.parse('empty.feature', '# just a comment\n')).toEqual({ ok: true, value: { file: 'empty.feature', tags: [], rules: [] } });
  });

  it('reports syntax errors with the file name', () => {
    const result = cucumberGherkin.parse('bad.feature', 'Scenario: no feature\n');
    expect(!result.ok && result.error).toMatch(/^bad\.feature: Parser errors:\n\(1:1\): expected:/u);
  });
});
