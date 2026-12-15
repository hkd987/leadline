import { describe, expect, it } from 'vitest';
import { err, ok } from '@leadline/core';
import { MAX3, pythonProject } from './harness.ts';

const PLAN_KEYS = ['max3#max3-returns-largest-input', 'slot#slot-defined-for-every-name'];

describe('leadline plan', () => {
  it('lists rules without evidence, with where to find them and how to name the run', async () => {
    const h = await pythonProject();
    const r = await h.run('plan');
    expect(r.code).toBe(0);
    expect(r.out.split('\n').slice(0, 7)).toEqual([
      'Rules that need a proof attempt: 2',
      '',
      '  missing  max3#max3-returns-largest-input (bounds)',
      '           rule      features/helpers.feature:4  max3 returns the largest input',
      '           function  src/app/domain/max3.py:1  src/app/domain/max3.py#max3',
      '           run as    .code-proof/breeze/max3--max3-returns-largest-input',
      '',
    ]);
    expect(r.out).toContain('budget 20 minutes a rule');
  });

  it('prints JSON for the agent skill', async () => {
    const h = await pythonProject();
    const r = await h.run('plan', '--json');
    const plan = JSON.parse(r.out) as { budgetMinutesPerRule: number; pending: { key: string }[] };
    expect(plan.budgetMinutesPerRule).toBe(20);
    expect(plan.pending.map((p) => p.key)).toEqual(PLAN_KEYS);
    expect(plan.pending[0]).toMatchObject({
      state: 'missing',
      rule: { symbol: 'max3', pattern: 'bounds', assumes: ['integers only'], scenarios: ['three numbers'] },
      function: { id: 'src/app/domain/max3.py#max3', language: 'python', file: 'src/app/domain/max3.py', line: 1 },
      files: ['src/app/domain/max3.py'],
      runName: 'max3--max3-returns-largest-input',
      evidencePath: '.leadline/evidence/max3/max3-returns-largest-input',
    });
  });

  it('lists stale evidence with the reason, and nothing once everything is fresh', async () => {
    const h = await pythonProject();
    h.codeProof('.leadline/code-proof');
    await h.run('record', h.copyRun('max3-python', 'max3--max3-returns-largest-input'));
    await h.run('record', h.copyRun('slot-python', 'slot--slot-defined-for-every-name'));
    expect(await h.run('plan')).toMatchObject({ code: 0, out: 'Nothing to prove: every resolved rule has evidence for its current text and source.' });
    h.write('src/app/domain/max3.py', MAX3.replace('a >= b', 'a > b'));
    const r = await h.run('plan');
    expect(r.out).toContain('  stale    max3#max3-returns-largest-input (bounds)');
    expect(r.out).toContain('           why       the function or a function it calls changed');
  });

  it('limits the list to rules and functions changed since a git ref', async () => {
    const h = await pythonProject();
    h.fakes.changed = ok(['src/app/domain/slot.py']);
    const r = await h.run('plan', '--since', 'main', '--json');
    expect((JSON.parse(r.out) as { pending: { key: string }[] }).pending.map((p) => p.key)).toEqual([PLAN_KEYS[1]]);
    h.fakes.changed = ok(['features/helpers.feature']);
    expect((JSON.parse((await h.run('plan', '--since', 'main', '--json')).out) as { pending: unknown[] }).pending).toHaveLength(2);
    h.fakes.changed = ok(['README.md']);
    expect((await h.run('plan', '--since', 'main')).out).toBe('Nothing to prove among the rules and functions changed since main.');
    h.fakes.changed = err('unknown revision main');
    expect(await h.run('plan', '--since', 'main')).toMatchObject({ code: 2, err: 'unknown revision main' });
  });

  it('reports problems and exits 1 on errors', async () => {
    const h = await pythonProject();
    h.write('features/bad.feature', 'Feature: Bad\n\n  @proves:max3\n  Rule: no pattern here\n');
    const r = await h.run('plan');
    expect(r.code).toBe(1);
    expect(r.out).toContain('Problems:\n  features/bad.feature:4: error missing-pattern: ');
  });

  it('exits 2 without a usable config', async () => {
    const h = await pythonProject();
    expect((await h.run('plan', '--config', 'other.json')).err).toBe('Cannot read other.json: no such file. Run "leadline init" to create it.');
    h.write('leadline.json', '{');
    expect((await h.run('plan')).err).toMatch(/^leadline.json is not valid JSON: /u);
    h.write('leadline.json', '{"schemaVersion": 1}');
    expect(await h.run('plan')).toMatchObject({ code: 2, err: expect.stringMatching(/^leadline.json is invalid:\n {2}- /u) as unknown });
  });
});
