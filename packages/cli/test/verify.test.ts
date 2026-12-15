import { readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { describe, expect, it } from 'vitest';
import { err, ok } from '@leadline/core';
import { CODE_PROOF_COMMIT } from '../src/commands.ts';
import { PIN_FIX } from '../src/project.ts';
import type { Harness } from './harness.ts';
import { MAX3, pythonProject } from './harness.ts';

const MAX3_KEY = 'max3#max3-returns-largest-input';
const SLOT_KEY = 'slot#slot-defined-for-every-name';
const MAX3_EVIDENCE = '.leadline/evidence/max3/max3-returns-largest-input';
const SLOT_EVIDENCE = '.leadline/evidence/slot/slot-defined-for-every-name';

/** A project with max3 proved and, unless `proveOnly`, slot refuted. */
async function recorded(proveOnly = false): Promise<Harness> {
  const h = await pythonProject();
  if (proveOnly) {
    h.write('features/helpers.feature', h.read('features/helpers.feature').split('  @proves:slot')[0] ?? '');
  }
  await h.run('record', h.copyRun('max3-python', 'max3--max3-returns-largest-input'));
  if (!proveOnly) {
    await h.run('record', h.copyRun('slot-python', 'slot--slot-defined-for-every-name'));
  }
  return h;
}

function editEntry(h: Harness, dir: string, edit: (entry: Record<string, unknown>) => void): void {
  const file = join(h.root, dir, 'entry.json');
  const entry = JSON.parse(readFileSync(file, 'utf8')) as Record<string, unknown>;
  edit(entry);
  writeFileSync(file, JSON.stringify(entry));
}

describe('leadline verify', () => {
  it('passes fresh proofs after re-checking them with Lean', async () => {
    const h = await recorded(true);
    const r = await h.run('verify');
    expect(r.code).toBe(0);
    expect(r.out.split('\n')).toEqual([
      'Leadline verify (advisory mode)',
      '',
      `  proved  ${MAX3_KEY}  rule proved on model (Breeze)`,
      '',
      '1 rule: 1 proved. Verdict: pass.',
      'Re-checked 1 of 1 fresh entries.',
      "A proved rule holds on Breeze's model of the function under its Assumes: lines; it says nothing about I/O, adapters or the deployed system.",
    ]);
    expect(h.fakes.checked).toEqual([`${MAX3_EVIDENCE}/Verify.lean`]);
  });

  it('fails on a refuted rule and replays its counterexample', async () => {
    const h = await recorded();
    const r = await h.run('verify');
    expect(r.code).toBe(1);
    expect(r.out).toContain(`  refuted  ${SLOT_KEY}  counterexample found on model (Breeze); the counterexample replays`);
    expect(r.out).toContain('2 rules: 1 proved, 1 refuted. Verdict: fail.');
    expect(h.fakes.replayed).toEqual([SLOT_EVIDENCE]);
    h.fakes.replay = { kind: 'not-run', reason: 'python3 is not installed' };
    expect((await h.run('verify')).out).toContain('; replay not run: python3 is not installed');
    h.fakes.replay = { kind: 'not-reproduced' };
    expect((await h.run('verify')).out).toContain(`  recheck-failed  ${SLOT_KEY}  evidence failed the re-check; the counterexample no longer reproduces`);
  });

  it('re-runs the differential test against the live files the source hash covers', async () => {
    const h = await recorded();
    expect(await h.run('verify')).toMatchObject({ code: 1 });
    expect(h.fakes.difftested).toEqual([
      { dir: MAX3_EVIDENCE, live: ['src/app/domain/max3.py'] },
      { dir: SLOT_EVIDENCE, live: ['src/app/domain/slot.py'] },
    ]);
  });

  it('fails evidence whose differential test disagrees with the live code or does not run to the end', async () => {
    const h = await recorded(true);
    h.fakes.difftest = { kind: 'disagreed', detail: 'difftest max3: 40 agreed, 3 disagreed' };
    let r = await h.run('verify');
    expect(r.code).toBe(1);
    expect(r.out).toContain(
      `recheck-failed  ${MAX3_KEY}  evidence failed the re-check; the differential test disagrees with the live code: difftest max3: 40 agreed, 3 disagreed`,
    );
    h.fakes.difftest = { kind: 'failed', reason: 'difftest/run.sh exited 2: no node' };
    r = await h.run('verify');
    expect(r.code).toBe(1);
    expect(r.out).toContain('the differential test did not run to the end: difftest/run.sh exited 2: no node');
  });

  it('notes a differential test that cannot run here, and a proof without one', async () => {
    const h = await recorded();
    h.fakes.replay = { kind: 'reproduced' };
    h.fakes.difftest = { kind: 'not-checkable', reason: 'difftest max3: not checkable here (no ASan)' };
    let r = await h.run('verify');
    expect(r.out).toContain(`  proved   ${MAX3_KEY}   rule proved on model (Breeze); differential test not checkable here: difftest max3: not checkable here (no ASan)`);
    h.fakes.difftest = { kind: 'none' };
    r = await h.run('verify');
    expect(r.out).toContain(`  proved   ${MAX3_KEY}   rule proved on model (Breeze); no differential test in the evidence: nothing compares the model with the live code`);
    expect(r.out).toContain(`  refuted  ${SLOT_KEY}  counterexample found on model (Breeze); the counterexample replays`);
  });

  it('marks evidence that fails the checker, checks as the wrong verdict or names another theorem', async () => {
    const h = await recorded(true);
    h.fakes.check = () => ({ kind: 'failed', reason: 'audit: sorry found' });
    let r = await h.run('verify');
    expect(r.code).toBe(1);
    expect(r.out).toContain(`recheck-failed  ${MAX3_KEY}  evidence failed the re-check; ${MAX3_EVIDENCE}/Verify.lean: audit: sorry found`);
    h.fakes.check = () => ({ kind: 'passed', theorem: 'max3_not_ok', verdict: 'refutation' });
    r = await h.run('verify');
    expect(r.out).toContain(`${MAX3_EVIDENCE}/Verify.lean checks as a refutation, but the entry records proved`);
    h.fakes.check = () => ({ kind: 'passed', theorem: 'other_ok', verdict: 'proof' });
    expect((await h.run('verify')).out).toContain('the checked files prove other_ok, but the entry names max3_ok');
    editEntry(h, MAX3_EVIDENCE, (e) => {
      delete e['theorem'];
    });
    expect((await h.run('verify')).out).toContain('the checked files prove other_ok, but the entry names no theorem');
    rmSync(join(h.root, MAX3_EVIDENCE, 'Verify.lean'));
    expect((await h.run('verify')).out).toContain('evidence failed the re-check; the evidence holds no Verify.lean');
  });

  it('compares hashes only with --no-recheck, and says so', async () => {
    const h = await recorded(true);
    const r = await h.run('verify', '--no-recheck');
    expect(r.code).toBe(0);
    expect(r.out).toContain('Re-check skipped (--no-recheck): hashes were compared, but no proof was re-checked.');
    expect(h.fakes.checked).toEqual([]);
  });

  it('re-checks only evidence changed since a ref', async () => {
    const h = await recorded();
    h.fakes.changed = ok([`${SLOT_EVIDENCE}/entry.json`]);
    const r = await h.run('verify', '--changed-since', 'origin/main');
    expect(r.out).toContain('Re-checked 1 of 2 fresh entries; the rest are unchanged since origin/main.');
    const j = await h.run('verify', '--changed-since', 'origin/main', '--json');
    expect(JSON.parse(j.out)).toMatchObject({ recheck: { skipped: false, rechecked: 1, fresh: 2, changedSince: 'origin/main' } });
    expect(h.fakes.checked).toEqual([`${SLOT_EVIDENCE}/Verify.lean`, `${SLOT_EVIDENCE}/Verify.lean`]);
    h.fakes.changed = err('bad ref');
    expect(await h.run('verify', '--changed-since', 'x')).toMatchObject({ code: 2, err: 'bad ref' });
  });

  it('runs as many checks at once as --jobs says, by default one per CPU', async () => {
    const h = await recorded();
    await h.run('verify');
    expect(h.fakes.maxRunning).toBe(2);
    h.fakes.maxRunning = 0;
    await h.run('verify', '--jobs', '1');
    expect(h.fakes.maxRunning).toBe(1);
    expect(h.fakes.checked).toEqual([`${MAX3_EVIDENCE}/Verify.lean`, `${SLOT_EVIDENCE}/Verify.lean`, `${MAX3_EVIDENCE}/Verify.lean`, `${SLOT_EVIDENCE}/Verify.lean`]);
    for (const bad of ['0', '1.5', 'two']) {
      expect(await h.run('verify', '--jobs', bad)).toMatchObject({ code: 2, err: `--jobs takes a whole number of at least 1; got "${bad}".` });
    }
  });

  it('remembers passes in the user cache folder, only for a code-proof copy whose commit it knows', async () => {
    const h = await recorded(true);
    const cacheOf = async (...args: string[]) => {
      h.fakes.caches.length = 0;
      await h.run('verify', ...args);
      return h.fakes.caches[0];
    };
    const home = h.deps.env;
    expect(await cacheOf()).toEqual({ dir: `${h.root}/home/.cache/leadline/rechecks`, codeProofCommit: CODE_PROOF_COMMIT });
    h.deps = { ...h.deps, env: { ...home, XDG_CACHE_HOME: '/xdg' } };
    expect(await cacheOf()).toEqual({ dir: '/xdg/leadline/rechecks', codeProofCommit: CODE_PROOF_COMMIT });
    h.deps = { ...h.deps, env: { ...home, XDG_CACHE_HOME: '' } };
    expect((await cacheOf())?.dir).toBe(`${h.root}/home/.cache/leadline/rechecks`);
    expect(await cacheOf('--no-cache')).toBeUndefined();
    h.deps = { ...h.deps, env: { LEADLINE_CODE_PROOF: '.leadline/code-proof' } };
    expect(await cacheOf()).toBeUndefined();
    h.deps = { ...h.deps, env: home };
    h.fakes.head = () => undefined;
    expect(await cacheOf()).toBeUndefined();
  });

  it('says how many checks came from the cache', async () => {
    const h = await recorded(true);
    h.fakes.check = () => ({ kind: 'passed', theorem: 'max3_ok', verdict: 'proof', cached: true });
    h.fakes.difftest = { kind: 'agreed', cached: true };
    const r = await h.run('verify');
    expect(r.code).toBe(0);
    expect(r.out).toContain(
      'Re-checked 1 of 1 fresh entries (1 passed before on this machine with the same files, code-proof commit and Lean; --no-cache runs them again).',
    );
    expect(JSON.parse((await h.run('verify', '--json')).out)).toMatchObject({ recheck: { rechecked: 1, cached: 1, fresh: 1 } });
    h.fakes.difftest = { kind: 'agreed' };
    expect(JSON.parse((await h.run('verify', '--json')).out)).toMatchObject({ recheck: { rechecked: 1, cached: 0, fresh: 1 } });
    h.fakes.difftest = { kind: 'none' };
    expect(JSON.parse((await h.run('verify', '--json')).out)).toMatchObject({ recheck: { rechecked: 1, cached: 1, fresh: 1 } });
  });

  it('warns when the code-proof copy it re-checks with is not at the pinned commit', async () => {
    const h = await recorded(true);
    expect((await h.run('verify')).err).toBe('');
    h.fakes.head = () => undefined;
    const r = await h.run('verify', '--json');
    expect(r.code).toBe(0);
    expect(r.err).toBe(
      `Warning: the code-proof copy in ${h.root}/.leadline/code-proof is not a git checkout, so its commit is unknown, but leadline.json pins ${CODE_PROOF_COMMIT.slice(0, 12)}. The re-check may not match CI, which uses the pinned commit. ${PIN_FIX}`,
    );
    expect(JSON.parse(r.out)).toMatchObject({ verdict: 'pass' });
    expect((await h.run('verify', '--no-recheck')).err).toBe('');
  });

  it('exits 2 when it cannot re-check', async () => {
    const h = await recorded(true);
    rmSync(join(h.root, '.leadline/code-proof'), { recursive: true });
    expect(await h.run('verify')).toMatchObject({
      code: 2,
      err: 'No code-proof checkout found to re-check the evidence with. Pass --code-proof <dir>, set LEADLINE_CODE_PROOF, or run with --no-recheck to compare hashes only.',
    });
    expect((await h.run('verify', '--code-proof', 'nope')).err).toMatch(/^nope holds no Breeze checker .* Pass --code-proof <dir>/u);
    h.codeProof('.leadline/code-proof');
    h.fakes.check = () => ({ kind: 'unavailable', reason: 'Lean (lake) is not installed; install it with elan' });
    expect(await h.run('verify')).toMatchObject({
      code: 2,
      err: `Cannot re-check ${MAX3_EVIDENCE}: Lean (lake) is not installed; install it with elan. Install Lean with elan, or run with --no-recheck to compare hashes only.`,
    });
  });

  it('warns on stale and missing evidence in advisory mode and fails in enforced mode', async () => {
    const h = await recorded(true);
    h.write('features/helpers.feature', `${h.read('features/helpers.feature')}\n  @proves:max2 @pattern:bounds\n  Rule: max2 returns the larger input\n    Assumes: integers\n`);
    h.write('src/app/domain/max3.py', MAX3.replace('a >= b', 'a > b'));
    let r = await h.run('verify');
    expect(r.code).toBe(0);
    expect(r.out).toContain('  missing  max2#max2-returns-larger-input   no evidence yet');
    expect(r.out).toContain(`  stale    ${MAX3_KEY}  the function or a function it calls changed`);
    expect(r.out).toContain('Verdict: warn.');
    const config = JSON.parse(h.read('leadline.json')) as { policy: { mode: string } };
    config.policy.mode = 'enforced';
    h.write('leadline.json', JSON.stringify(config));
    r = await h.run('verify', '--json');
    expect(r.code).toBe(1);
    expect(JSON.parse(r.out)).toMatchObject({
      mode: 'enforced',
      verdict: 'fail',
      summary: { stale: 1, missing: 1, total: 2 },
      recheck: { skipped: false, rechecked: 0, fresh: 0 },
      results: [{ key: 'max2#max2-returns-larger-input', verdict: 'fail' }, { key: MAX3_KEY, state: 'stale', evidencePath: MAX3_EVIDENCE }],
    });
  });

  it('shows sign-offs on inconclusive evidence, orphans and problems', async () => {
    const h = await recorded(true);
    editEntry(h, MAX3_EVIDENCE, (e) => {
      e['result'] = 'inconclusive';
      e['signOff'] = { reviewer: 'sam' };
    });
    h.write('.leadline/evidence/gone/old/entry.json', h.read(`${MAX3_EVIDENCE}/entry.json`).replace(/"max3"/gu, '"gone"').replace(/max3\/max3-returns-largest-input/gu, 'gone/old').replace('max3-returns-largest-input', 'old'));
    h.write('features/broken.feature', 'Feature: Broken\n\n  @proves:max3 @pattern:sideways\n  Rule: broken\n');
    const r = await h.run('verify', '--changed-since', 'main');
    expect(r.code).toBe(1);
    expect(r.out).toContain(`inconclusive  ${MAX3_KEY}  inconclusive: nothing was established; signed off by sam`);
    expect(r.out).toContain('orphaned      gone#old');
    expect(r.out).toContain('Problems:\n  features/broken.feature:4: error unknown-pattern: ');
  });

  it('reports an empty project', async () => {
    const h = await pythonProject();
    h.write('features/helpers.feature', 'Feature: Nothing tagged\n');
    expect((await h.run('verify')).out).toContain('No rules tagged @proves yet.\n\n0 rules: none. Verdict: pass.');
  });
});
