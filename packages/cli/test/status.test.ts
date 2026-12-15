import { describe, expect, it } from 'vitest';
import { pythonProject } from './harness.ts';

describe('leadline status', () => {
  it('summarizes rules and functions from hashes', async () => {
    const h = await pythonProject();
    h.codeProof('.leadline/code-proof');
    await h.run('record', h.copyRun('max3-python', 'max3--max3-returns-largest-input'));
    h.write('features/broken.feature', 'Feature: Broken\n\n  @proves:max3 @pattern:sideways\n  Rule: broken\n');
    const r = await h.run('status');
    expect(r.code).toBe(0);
    expect(r.out.split('\n')).toEqual([
      'Leadline status (advisory mode; from hashes, nothing re-checked)',
      '',
      'Rules: 2 (1 proved, 1 missing)',
      '  proved   max3#max3-returns-largest-input   rule proved on model (Breeze)',
      '  missing  slot#slot-defined-for-every-name  no evidence yet',
      '',
      'Functions: 2',
      '  max3  src/app/domain/max3.py:1  1 rule, 1 proved',
      '  slot  src/app/domain/slot.py:4  1 rule, 0 proved',
      '',
      'Problems: 2; run "leadline lint" for details.',
    ]);
  });

  it('prints JSON for dashboards, including orphaned evidence', async () => {
    const h = await pythonProject();
    h.codeProof('.leadline/code-proof');
    await h.run('record', h.copyRun('max3-python', 'max3--max3-returns-largest-input'));
    h.write('features/helpers.feature', h.read('features/helpers.feature').replace('@proves:max3 @pattern:bounds', '@proves:max3 @pattern:bounds @id:renamed'));
    const r = await h.run('status', '--json');
    expect(JSON.parse(r.out)).toMatchObject({
      mode: 'advisory',
      summary: { missing: 2, orphaned: 1, total: 3 },
      functions: [
        { symbol: 'max3', rules: 1, states: { missing: 1 } },
        { symbol: 'slot', rules: 1 },
      ],
      rules: [{ key: 'max3#max3-returns-largest-input', state: 'orphaned' }, { key: 'max3#renamed' }, { key: 'slot#slot-defined-for-every-name' }],
      problems: [],
    });
  });

  it('leaves out the problems line when there are none', async () => {
    const h = await pythonProject();
    expect((await h.run('status')).out).not.toContain('Problems');
  });

  it('exits 2 without a config, as every command that reads one does', async () => {
    const h = await pythonProject();
    for (const command of ['status', 'verify', 'lint', 'plan', 'record']) {
      expect((await h.run(command, ...(command === 'record' ? ['run'] : []), '--config', 'missing.json')).code).toBe(2);
    }
  });
});
