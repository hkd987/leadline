import { describe, expect, it } from 'vitest';
import { decodeConfig, defaultConfig, encodeConfig } from './config.ts';

describe('config', () => {
  it('round-trips the default config', () => {
    const config = defaultConfig(['typescript', 'python'], 'abc123');
    expect(config.domain).toEqual({ typescript: ['src/domain/**/*.ts'], python: ['src/**/domain/**/*.py'] });
    expect(decodeConfig(encodeConfig(config))).toEqual({ ok: true, value: config });
  });

  it('encodes domain languages in a fixed order', () => {
    expect(Object.keys(encodeConfig(defaultConfig(['python', 'java', 'typescript'], 'c'))['domain'] as object)).toEqual([
      'typescript', 'java', 'python',
    ]);
  });

  it('fills policy and budget defaults and allows $schema', () => {
    const result = decodeConfig({
      $schema: 'x', schemaVersion: 1, features: ['f/*.feature'], domain: { java: ['**/*.java'] }, codeProof: { commit: 'c' },
    });
    expect(result).toEqual({
      ok: true,
      value: {
        schemaVersion: 1, features: ['f/*.feature'], domain: { java: ['**/*.java'] }, codeProof: { commit: 'c' },
        policy: { mode: 'advisory', minRulesPerFunction: 1, scope: 'tagged' }, budgetMinutesPerRule: 20,
      },
    });
  });

  it('fills defaults for a partial policy', () => {
    const result = decodeConfig({
      schemaVersion: 1, features: ['a'], domain: { java: ['b'] }, codeProof: { commit: 'c' }, policy: { mode: 'enforced' },
    });
    expect(result.ok && result.value.policy).toEqual({ mode: 'enforced', minRulesPerFunction: 1, scope: 'tagged' });
    const other = decodeConfig({
      schemaVersion: 1, features: ['a'], domain: { java: ['b'] }, codeProof: { commit: 'c' }, policy: { minRulesPerFunction: 2 },
    });
    expect(other.ok && other.value.policy).toEqual({ mode: 'advisory', minRulesPerFunction: 2, scope: 'tagged' });
    const exported = decodeConfig({
      schemaVersion: 1, features: ['a'], domain: { java: ['b'] }, codeProof: { commit: 'c' }, policy: { scope: 'exported' },
    });
    expect(exported.ok && exported.value.policy.scope).toBe('exported');
  });

  it('rejects non-objects', () => {
    expect(decodeConfig('x')).toEqual({ ok: false, error: ['config must be a JSON object'] });
  });

  it('reports every problem', () => {
    const result = decodeConfig({
      schemaVersion: 2,
      features: 'features',
      domain: { cobol: ['x'] },
      codeProof: { commit: '', branch: 'main' },
      policy: { mode: 'strict', minRulesPerFunction: 0, scope: 'everything', other: 1 },
      budgetMinutesPerRule: 0,
      surprise: true,
    });
    expect(result).toEqual({
      ok: false,
      error: [
        'surprise: is not a known field',
        'schemaVersion: must be 1',
        'features: must be a non-empty list of non-empty strings',
        'codeProof.branch: is not a known field',
        'codeProof.commit: must be a non-empty string',
        'budgetMinutesPerRule: must be an integer of at least 1',
        'domain.cobol: is not a known field',
        'policy.other: is not a known field',
        'policy.mode: must be one of: advisory, enforced',
        'policy.minRulesPerFunction: must be an integer of at least 1',
        'policy.scope: must be one of: tagged, exported',
      ],
    });
  });

  it('requires at least one domain language and the required sections', () => {
    expect(decodeConfig({ schemaVersion: 1, features: ['a'], domain: {}, codeProof: { commit: 'c' } })).toEqual({
      ok: false,
      error: ['domain: must list globs for at least one of: typescript, java, python'],
    });
    expect(decodeConfig({ schemaVersion: 1, features: ['a'] })).toEqual({
      ok: false,
      error: ['domain: is required', 'codeProof: is required'],
    });
    expect(decodeConfig({ schemaVersion: 1, features: ['a'], domain: { java: [] }, codeProof: { commit: 'c' } })).toEqual({
      ok: false,
      error: ['domain.java: must be a non-empty list of non-empty strings'],
    });
    expect(decodeConfig({ schemaVersion: 1, features: ['a'], domain: { java: [1] }, codeProof: { commit: 'c' } })).toEqual({
      ok: false,
      error: ['domain.java: must be a non-empty list of non-empty strings'],
    });
  });
});
