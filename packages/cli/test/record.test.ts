import { readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { describe, expect, it } from 'vitest';
import { err } from '@leadline/core';
import { CODE_PROOF_COMMIT } from '../src/commands.ts';
import { PIN_FIX } from '../src/project.ts';
import { pythonProject } from './harness.ts';

const MAX3_RUN = 'max3--max3-returns-largest-input';
const SLOT_RUN = 'slot--slot-defined-for-every-name';
const MAX3_EVIDENCE = '.leadline/evidence/max3/max3-returns-largest-input';

interface EntryJson {
  result: string;
  theorem?: string;
  codeProofCommit: string;
  leanToolchain: string;
  durationSeconds?: number;
  counterexample?: { inputs: string; regressionTest?: string };
}

const entryAt = (h: { read: (p: string) => string }, dir: string): EntryJson => JSON.parse(h.read(`${dir}/entry.json`)) as EntryJson;

describe('leadline record', () => {
  it('records a proof with hashes, the pinned commit and the Lean toolchain', async () => {
    const h = await pythonProject();
    const r = await h.run('record', h.copyRun('max3-python', MAX3_RUN), '--duration', '93.5');
    expect(r).toMatchObject({ code: 0, err: '' });
    expect(r.out.split('\n')).toEqual([
      'Recorded max3#max3-returns-largest-input: rule proved on model (Breeze) (no bug found in the encoding).',
      `Evidence: ${MAX3_EVIDENCE}/ (9 files). Commit it with the change.`,
    ]);
    expect(entryAt(h, MAX3_EVIDENCE)).toMatchObject({
      result: 'proved',
      theorem: 'max3_ok',
      codeProofCommit: CODE_PROOF_COMMIT,
      leanToolchain: 'leanprover/lean4:v4.35.0',
      durationSeconds: 93.5,
    });
    expect(h.read(`${MAX3_EVIDENCE}/Verify.lean`)).toContain('theorem max3_ok');
  });

  it('records a counterexample, with its regression test, and asks for one when missing', async () => {
    const h = await pythonProject();
    const run = h.copyRun('slot-python', SLOT_RUN);
    let r = await h.run('record', run);
    expect(r.out).toContain('Counterexample: The proof witnesses a hash');
    expect(r.out).toContain('Write a regression test for the counterexample and record again with --regression-test <path>.');
    h.write('tests/test_slot.py', 'def test_slot(): pass\n');
    r = await h.run('record', run, '--regression-test', 'tests/test_slot.py', '--json');
    expect(r.code).toBe(0);
    expect(JSON.parse(r.out)).toMatchObject({ result: 'refuted', counterexample: { regressionTest: 'tests/test_slot.py' } });
  });

  it('points at the report when the run names no witness', async () => {
    const h = await pythonProject();
    const run = h.copyRun('slot-python', SLOT_RUN);
    const report = join(h.root, run, 'REPORT.md');
    writeFileSync(report, readFileSync(report, 'utf8').replace('## Witness', '## Notes'));
    expect((await h.run('record', run)).out).toContain('Counterexample: see REPORT.md');
  });

  it('records an inconclusive run and says enforced mode needs a sign-off', async () => {
    const h = await pythonProject();
    const run = h.copyRun('max3-python', MAX3_RUN);
    const report = join(h.root, run, 'REPORT.md');
    writeFileSync(report, readFileSync(report, 'utf8').replace('breeze lane: no bug found in the encoding', 'breeze lane: inconclusive'));
    rmSync(join(h.root, run, 'Verify.lean'));
    const r = await h.run('record', run);
    expect(entryAt(h, MAX3_EVIDENCE).theorem).toBeUndefined();
    expect(r.out).toContain('max3#max3-returns-largest-input: inconclusive: nothing was established (inconclusive).');
    expect(r.out).toContain('Enforced mode fails on inconclusive evidence until a reviewer signs it off.');
  });

  it('takes the rule from --rule when the folder is named otherwise', async () => {
    const h = await pythonProject();
    const run = h.copyRun('max3-python', 'max3-attempt-2');
    expect((await h.run('record', run)).err).toBe(
      'The run folder max3-attempt-2 does not name a rule. Name it as "leadline plan" says, or pass --rule <symbol#rule-id>.',
    );
    expect((await h.run('record', run, '--rule', 'max3#nope')).err).toBe('No rule max3#nope. Run "leadline plan" to list the rules and their keys.');
    expect((await h.run('record', run, '--rule', 'max3#max3-returns-largest-input')).code).toBe(0);
  });

  it('refuses runs that are incomplete, for another function, or for a rule that does not resolve', async () => {
    const h = await pythonProject();
    const incomplete = await h.run('record', 'nowhere');
    expect(incomplete.code).toBe(1);
    expect(incomplete.err).toMatch(/^Not recorded: nowhere is not a complete Breeze run.\n {2}- /u);
    const wrong = await h.run('record', h.copyRun('max3-python', SLOT_RUN));
    expect(wrong).toMatchObject({ code: 1, err: 'Not recorded: the run proves max3, but slot#slot-defined-for-every-name is about slot.' });
    h.write('src/app/domain/slot.py', 'def other():\n    return 1\n');
    const unresolved = await h.run('record', h.copyRun('slot-python', `${SLOT_RUN}-x`), '--rule', 'slot#slot-defined-for-every-name');
    expect(unresolved.code).toBe(1);
    expect(unresolved.err.split('\n')).toEqual([
      'Not recorded: slot#slot-defined-for-every-name does not resolve to a domain function.',
      '  features/helpers.feature:12: error unresolved-symbol: @proves:slot matches no function in the domain globs (domain.python); adapters and I/O are out of scope.',
    ]);
  });

  it('checks its flags', async () => {
    const h = await pythonProject();
    const max3 = h.copyRun('max3-python', MAX3_RUN);
    expect((await h.run('record', max3, '--duration', '1e3')).err).toBe('--duration takes a number of seconds; got "1e3".');
    expect((await h.run('record', max3, '--regression-test', 'missing.py')).err).toBe(
      `--regression-test missing.py does not exist; give its path relative to ${h.root}.`,
    );
    h.write('tests/test_max3.py', '\n');
    expect(await h.run('record', max3, '--regression-test', 'tests/test_max3.py')).toMatchObject({
      code: 2,
      err: "--regression-test is for a counterexample, and this run's result is proved.",
    });
    expect(await h.run('record', max3, '--code-proof', 'nope')).toMatchObject({
      code: 2,
      err: 'nope holds no Breeze checker (skills/code-proof/breeze/bin/breeze_check.py); point it at a code-proof checkout.',
    });
  });

  it('uses the toolchain of the checkout it finds, or "unknown"', async () => {
    const h = await pythonProject({ LEADLINE_CODE_PROOF: 'cp' });
    h.codeProof('cp');
    const max3 = h.copyRun('max3-python', MAX3_RUN);
    await h.run('record', max3);
    expect(entryAt(h, MAX3_EVIDENCE).leanToolchain).toBe('leanprover/lean4:v4.35.0');
    const none = await pythonProject();
    rmSync(join(none.root, '.leadline/code-proof'), { recursive: true });
    none.codeProof('home/.claude/skills/code-proof');
    await none.run('record', none.copyRun('max3-python', MAX3_RUN));
    expect(entryAt(none, MAX3_EVIDENCE).leanToolchain).toBe('leanprover/lean4:v4.35.0');
    none.deps = { ...none.deps, toolchain: () => undefined };
    await none.run('record', none.copyRun('max3-python', MAX3_RUN));
    expect(entryAt(none, MAX3_EVIDENCE).leanToolchain).toBe('unknown');
  });

  it('refuses a code-proof copy it cannot confirm is at the pinned commit, unless told to', async () => {
    const h = await pythonProject();
    const run = h.copyRun('max3-python', MAX3_RUN);
    const fix = `${PIN_FIX} To record with this copy anyway, pass --any-code-proof.`;
    h.fakes.head = () => '0123456789abcdef0123';
    expect(await h.run('record', run)).toMatchObject({
      code: 2,
      err: `Not recorded: the code-proof copy in ${h.root}/.leadline/code-proof is at commit 0123456789ab, but leadline.json pins ${CODE_PROOF_COMMIT.slice(0, 12)}. ${fix}`,
    });
    expect(await h.run('record', run, '--any-code-proof')).toMatchObject({ code: 0 });
    expect(entryAt(h, MAX3_EVIDENCE).codeProofCommit).toBe('0123456789abcdef0123');
    h.fakes.head = () => undefined;
    expect((await h.run('record', run)).err).toBe(
      `Not recorded: the code-proof copy in ${h.root}/.leadline/code-proof is not a git checkout, so its commit is unknown, but leadline.json pins ${CODE_PROOF_COMMIT.slice(0, 12)}. ${fix}`,
    );
    rmSync(join(h.root, '.leadline/code-proof'), { recursive: true });
    expect(await h.run('record', run)).toMatchObject({ code: 2, err: `Not recorded: no code-proof copy found to confirm the pinned commit with. ${fix}` });
    expect(await h.run('record', run, '--any-code-proof')).toMatchObject({ code: 0 });
    expect(entryAt(h, MAX3_EVIDENCE)).toMatchObject({ codeProofCommit: 'unknown', leanToolchain: 'unknown' });
  });

  it('refuses a run of other code: a stale or missing copy of the source', async () => {
    const h = await pythonProject();
    const run = h.copyRun('max3-python', MAX3_RUN);
    h.write('src/app/domain/max3.py', h.read('src/app/domain/max3.py').replace('a >= b', 'a > b'));
    const stale = await h.run('record', run);
    expect(stale).toMatchObject({ code: 1 });
    expect(stale.err.split('\n')).toEqual([
      'Not recorded: the run is not about max3#max3-returns-largest-input as it is now:',
      '  - its copy of max3.py differs from src/app/domain/max3.py',
      'Prove the rule again on the current code and rule text.',
    ]);
    rmSync(join(h.root, run, 'max3.py'));
    expect((await h.run('record', run)).err).toContain('  - it holds no copy of src/app/domain/max3.py, so nothing shows which code it encoded');
    expect(h.read('.leadline/README.md')).toBeTruthy();
    expect(() => h.read(`${MAX3_EVIDENCE}/entry.json`)).toThrow();
  });

  it('refuses a run that does not quote the rule as it reads now', async () => {
    const h = await pythonProject();
    const run = h.copyRun('max3-python', MAX3_RUN);
    h.write('features/helpers.feature', h.read('features/helpers.feature').replace('Assumes: integers only', 'Assumes: integers or floats'));
    const r = await h.run('record', run);
    expect(r.code).toBe(1);
    expect(r.err).toContain('  - INPUT.md does not quote "Assumes: integers or floats"');
    h.write('features/helpers.feature', h.read('features/helpers.feature').replace('max3 returns the largest input', 'max3 returns its largest input'));
    expect((await h.run('record', run)).err).toContain('  - INPUT.md does not quote "Rule: max3 returns its largest input"');
  });

  it('compares a copy that cannot be read as different', async () => {
    const h = await pythonProject();
    const run = h.copyRun('max3-python', MAX3_RUN);
    const real = h.deps.fileSystem;
    h.deps = {
      ...h.deps,
      fileSystem: (root) => (root.endsWith(MAX3_RUN) ? { ...real(root), readText: () => Promise.resolve(err({ path: 'max3.py', message: 'unreadable' })) } : real(root)),
    };
    expect((await h.run('record', run)).err).toContain('  - its copy of max3.py differs from src/app/domain/max3.py');
  });

  it('refuses recorded evidence as a run, and leaves it in place', async () => {
    const h = await pythonProject();
    await h.run('record', h.copyRun('max3-python', MAX3_RUN));
    const before = h.read(`${MAX3_EVIDENCE}/entry.json`);
    expect(await h.run('record', MAX3_EVIDENCE)).toMatchObject({
      code: 2,
      err: `Not recorded: ${MAX3_EVIDENCE} is recorded evidence, not a Breeze run. Evidence comes only from a run of the rule on the current code: prove it again.`,
    });
    expect(h.read(`${MAX3_EVIDENCE}/entry.json`)).toBe(before);
  });

  it('exits 2 when it cannot write the evidence', async () => {
    const h = await pythonProject();
    h.write('.leadline/evidence', 'not a folder\n');
    const r = await h.run('record', h.copyRun('max3-python', MAX3_RUN));
    expect(r.code).toBe(2);
    expect(r.err).toMatch(/^Not recorded: cannot write /u);
  });
});
