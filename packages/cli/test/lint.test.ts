import { describe, expect, it } from 'vitest';
import { FEATURE, pythonProject } from './harness.ts';

describe('leadline lint', () => {
  it('passes a clean project', async () => {
    const h = await pythonProject();
    expect(await h.run('lint')).toEqual({ code: 0, out: '2 rules on 2 functions: 0 errors, 0 warnings.', err: '' });
  });

  it('warns about impure functions and too few rules, and fails on rules that do not resolve', async () => {
    const h = await pythonProject();
    h.write(
      'src/app/domain/max3.py',
      'import random\nfrom ..adapters import db\n\n\ndef max3(a, b, c):\n    return max(a, b, c) + random.random()\n',
    );
    h.write('src/app/adapters/__init__.py', '');
    h.write('features/more.feature', 'Feature: More\n\n  @proves:nowhere @pattern:total\n  Rule: nowhere is total\n    Assumes: nothing\n');
    const config = JSON.parse(h.read('leadline.json')) as { policy: { minRulesPerFunction: number } };
    config.policy.minRulesPerFunction = 2;
    h.write('leadline.json', JSON.stringify(config));
    const r = await h.run('lint');
    expect(r.code).toBe(1);
    expect(r.out.split('\n')).toEqual([
      'features/more.feature:4: error unresolved-symbol: @proves:nowhere matches no function in the domain globs (domain.python); adapters and I/O are out of scope.',
      expect.stringMatching(/^src\/app\/domain\/max3.py:5: warning nondeterministic: max3: reads random.random/u),
      expect.stringMatching(/^src\/app\/domain\/max3.py:5: warning imports-adapter: max3: its file imports random/u),
      expect.stringMatching(/^src\/app\/domain\/max3.py:5: warning imports-adapter: max3: its file imports \.\.adapters/u),
      'src/app/domain/max3.py:5: warning too-few-rules: max3: has 1 rule; the policy asks for at least 2',
      'src/app/domain/slot.py:4: warning too-few-rules: slot: has 1 rule; the policy asks for at least 2',
      '3 rules on 2 functions: 1 error, 5 warnings.',
    ]);
  });

  it('asks for a rule on each exported domain function when policy.scope is "exported"', async () => {
    const h = await pythonProject();
    h.write('src/app/domain/extra.py', 'def double(x):\n    return 2 * x\n\n\ndef _private(x):\n    return x\n');
    const config = JSON.parse(h.read('leadline.json')) as { policy: { mode: string; scope: string } };
    config.policy.scope = 'exported';
    h.write('leadline.json', JSON.stringify(config));
    const problem = (at: string, id: string): string =>
      `${at}: warning no-rule: ${id} is exported from the domain, but no rule proves it; policy.scope "exported" asks for a rule on each exported function`;
    expect((await h.run('lint')).out.split('\n')).toEqual([
      problem('src/app/domain/extra.py:1', 'src/app/domain/extra.py#double'),
      problem('src/app/domain/max3.py:5', 'src/app/domain/max3.py#max2'),
      '2 rules on 2 functions: 0 errors, 2 warnings.',
    ]);
    config.policy.mode = 'enforced';
    h.write('leadline.json', JSON.stringify(config));
    expect((await h.run('lint')).out).toContain('error no-rule: src/app/domain/extra.py#double');
    const verify = await h.run('verify', '--no-recheck');
    expect(verify.code).toBe(1);
    expect(verify.out).toContain('Verdict: fail.');
  });

  it('prints JSON', async () => {
    const h = await pythonProject();
    h.write('features/helpers.feature', FEATURE.replace('Assumes: integers only\n', ''));
    const r = await h.run('lint', '--json');
    expect(r.code).toBe(0);
    expect(JSON.parse(r.out)).toMatchObject({ rules: 2, functions: 2, problems: [{ severity: 'warning', code: 'no-assumes' }] });
  });
});
