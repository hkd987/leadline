import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { describe, expect, it } from 'vitest';
import type { RunOptions, RunResult, Runner } from './process.ts';
import {
  breezeChecker, breezeDifftest, difftestOutcome, findBreeze, breezeReader, breezeReplay, breezeToolchain, checkOutcome, isEvidenceFile, ledgerOf, readWitness,
  recheckKey, resultOf,
} from './breeze.ts';

const fixtures = fileURLToPath(new URL('../test/fixtures/breeze/', import.meta.url));

function scratchRun(files: Record<string, string>): string {
  const dir = mkdtempSync(join(tmpdir(), 'leadline-breeze-'));
  for (const [name, text] of Object.entries(files)) {
    mkdirSync(join(dir, name, '..'), { recursive: true });
    writeFileSync(join(dir, name), text);
  }
  return dir;
}

const FROZEN = `frozen: ${'a'.repeat(64)}\n`;
const verify = (theorem: string) => `namespace X\n/-! ## Encoding\n/-! ## Specification\n/-! ## Proof\ntheorem ${theorem} : True := trivial\nend X\n`;

describe('breezeReader on recorded runs (contract)', () => {
  it('reads a proved run', async () => {
    const run = await breezeReader.read(join(fixtures, 'max3-python'));
    expect(run).toEqual({
      ok: true,
      value: {
        dir: join(fixtures, 'max3-python'),
        name: 'max3-python',
        entryFunction: 'max3',
        outcome: 'no bug found in the encoding',
        result: 'proved',
        theorem: 'max3_ok',
        semantics: ['wp'],
        frozenHash: '818913cbf9d840d653959bb988297ed00edac71714322784c54553033b2420dc',
        input: readFileSync(join(fixtures, 'max3-python', 'INPUT.md'), 'utf8'),
        evidenceFiles: [
          'INPUT.md', 'LEDGER.md', 'REPORT.md', 'Verify.lean', 'difftest/Run.lean', 'difftest/cases.txt', 'difftest/driver.py', 'difftest/run.sh',
          'max3.py',
        ],
      },
    });
  });

  it('reads a refuted run with its witness', async () => {
    const run = await breezeReader.read(join(fixtures, 'slot-python'));
    expect(run.ok && run.value).toMatchObject({ result: 'refuted', theorem: 'slot_not_ok', entryFunction: 'slot' });
    expect(run.ok && run.value.witness).toMatch(/^The proof witnesses a hash with/u);
  });

  it('reads a C refutation and a concurrent run', async () => {
    expect(await breezeReader.read(join(fixtures, 'sum-c'))).toMatchObject({ ok: true, value: { result: 'refuted', theorem: 'sum_not_ok' } });
    expect(await breezeReader.read(join(fixtures, 'counter-c'))).toMatchObject({
      ok: true,
      value: { result: 'refuted', semantics: ['sc'], theorem: 'count_twice_not_ok' },
    });
  });
});

describe('breezeReader on broken runs', () => {
  it('rejects a missing folder and a run without a report', async () => {
    expect(await breezeReader.read('/nonexistent/run')).toEqual({ ok: false, error: ['/nonexistent/run is not a Breeze run folder'] });
    expect(await breezeReader.read(scratchRun({ 'x.txt': '' }))).toEqual({
      ok: false,
      error: [
        'INPUT.md is missing; Breeze records the function and its source revision there',
        'REPORT.md is missing; the run has no result yet',
      ],
    });
  });

  it('rejects a report without the headline', async () => {
    const dir = scratchRun({ 'INPUT.md': 'x', 'REPORT.md': '\n# Something else\n' });
    expect(await breezeReader.read(dir)).toEqual({
      ok: false,
      error: ['REPORT.md must open with "# <function> — breeze lane: <outcome>"; found "# Something else"'],
    });
    expect(await breezeReader.read(scratchRun({ 'INPUT.md': 'x', 'REPORT.md': '' }))).toMatchObject({ ok: false });
  });

  it('rejects unfrozen specs, several theorems, and outcomes that contradict the theorem', async () => {
    const dir = scratchRun({
      'INPUT.md': 'x',
      'REPORT.md': '# f — breeze lane: no bug found in the encoding\n',
      'Verify.lean': `${verify('f_ok')}theorem g_ok : True := trivial\n`,
      'Verify_sc.lean': verify('f_not_ok'),
      'LEDGER_sc.md': FROZEN,
    });
    expect(await breezeReader.read(dir)).toEqual({
      ok: false,
      error: [
        'Verify.lean must hold exactly one theorem named <x>_ok or <x>_not_ok; found 2',
        'LEDGER.md has no "frozen: <sha256>" line; Breeze freezes the spec before the proof',
        'the outcome is "no bug found in the encoding" but the run has a refutation theorem',
      ],
    });
  });

  it('reads an inconclusive run without theorems and keeps only evidence files', async () => {
    const dir = scratchRun({
      'INPUT.md': 'x',
      'REPORT.md': '# calc - breeze lane: inconclusive\n',
      'fee.ts': 'export const f = 1;',
      '.lake/build/x.olean': 'bin',
      'a.out': 'bin',
    });
    expect(await breezeReader.read(dir)).toEqual({
      ok: true,
      value: { dir, name: basename(dir), entryFunction: 'calc', outcome: 'inconclusive', result: 'inconclusive', semantics: [], evidenceFiles: ['INPUT.md', 'REPORT.md', 'fee.ts'], input: 'x' },
    });
  });

  it('takes the last freeze hash in the ledger', async () => {
    const dir = scratchRun({
      'INPUT.md': 'x',
      'REPORT.md': '# f — breeze lane: no bug found in the encoding, under assumptions\n',
      'Verify.lean': verify('f_ok'),
      'LEDGER.md': `frozen: ${'1'.repeat(64)}\nfrozen: \`${'2'.repeat(64)}\`\n`,
    });
    expect(await breezeReader.read(dir)).toMatchObject({ ok: true, value: { result: 'proved', frozenHash: '2'.repeat(64) } });
  });
});

describe('resultOf', () => {
  it.each([
    ['no bug found in the encoding', ['f_ok'], { ok: true, value: 'proved' }],
    ['no bug found in the encoding', [], { ok: false, error: 'the outcome is "no bug found in the encoding" but the run has no checked theorem' }],
    ['bug confirmed', ['f_not_ok'], { ok: true, value: 'refuted' }],
    ['bug confirmed', ['f_ok'], { ok: false, error: 'the outcome is "bug confirmed" but the run has no `_not_ok` theorem' }],
    ['bug suspected', ['f_not_ok'], { ok: true, value: 'inconclusive' }],
    ['spurious counterexample', ['f_not_ok'], { ok: true, value: 'inconclusive' }],
    ['no counterexample found (not a search)', [], { ok: true, value: 'inconclusive' }],
  ])('%s with %j', (outcome, theorems, expected) => {
    expect(resultOf(outcome, theorems)).toEqual(expected);
  });
});

describe('readWitness', () => {
  it('prefers the template Call: line', () => {
    expect(readWitness('# x\n\n## Witness\n\n- Call: `f(-1)`.\n- Claimed violation: negative.\n\n## Evidence\n')).toBe('`f(-1)`');
  });

  it('falls back to the first paragraph, and to nothing', () => {
    expect(readWitness('## Witness\n\nPassing   a = 1\nfails.\n\nMore.\n')).toBe('Passing a = 1 fails');
    expect(readWitness('# x\n')).toBeUndefined();
    expect(readWitness('## Witness\n\n## Next\n')).toBeUndefined();
  });
});

describe('isEvidenceFile', () => {
  it.each([
    ['REPORT.md', 10, true],
    ['difftest/driver.py', 10, true],
    ['Replay.java', 10, true],
    ['a.out', 10, false],
    ['Makefile', 10, false],
    ['difftest/.lake/x.lean', 10, false],
    ['__pycache__/m.py', 10, false],
    ['big.log', 2 * 1024 * 1024, false],
  ])('%s (%i bytes) → %s', (path, bytes, expected) => {
    expect(isEvidenceFile(path, bytes)).toBe(expected);
  });
});

describe('checkOutcome', () => {
  it.each([
    ['breeze-check: PASS max3_ok (wp proof)\n', { kind: 'passed', theorem: 'max3_ok', verdict: 'proof' }],
    ['breeze-check: PASS slot_not_ok (refutation)', { kind: 'passed', theorem: 'slot_not_ok', verdict: 'refutation' }],
    ['breeze-check: FAIL frozen: hash differs\nlean output', { kind: 'failed', reason: 'frozen: hash differs' }],
    ['', { kind: 'failed', reason: 'unexpected checker output: ' }],
  ])('%j', (stdout, expected) => {
    expect(checkOutcome(stdout)).toEqual(expected);
  });
});

/** A fake Breeze folder inside a fake code-proof checkout; returns the Breeze folder. */
function codeProofCheckout(layout: 'repo' | 'skill' = 'repo'): string {
  const root = mkdtempSync(join(tmpdir(), 'leadline-code-proof-'));
  const dir = layout === 'repo' ? join(root, 'skills', 'code-proof', 'breeze') : join(root, 'breeze');
  mkdirSync(join(dir, 'bin'), { recursive: true });
  mkdirSync(join(dir, 'lean'), { recursive: true });
  writeFileSync(join(dir, 'bin', 'breeze_check.py'), '');
  writeFileSync(join(dir, 'bin', 'breeze_replay.py'), '');
  writeFileSync(join(dir, 'lean', 'lean-toolchain'), 'leanprover/lean4:v4.35.0\n');
  return dir;
}

describe('findBreeze', () => {
  it('finds Breeze in a repository checkout or an installed skill folder', () => {
    const repo = codeProofCheckout('repo');
    expect(findBreeze(join(repo, '..', '..', '..'))).toBe(repo);
    const skill = codeProofCheckout('skill');
    expect(findBreeze(join(skill, '..'))).toBe(skill);
    expect(findBreeze('/nonexistent')).toBeUndefined();
  });
});

function fakeRunner(results: Record<string, RunResult>): Runner & { calls: string[] } {
  const calls: string[] = [];
  const runner = (command: string, args: readonly string[], options: RunOptions): Promise<RunResult> => {
    calls.push([command, ...args.map((a) => a.split('/').at(-1)), `in ${options.cwd.split('/').at(-1)}`].join(' '));
    return Promise.resolve(results[command] ?? { kind: 'failed', reason: `${command} is not installed`, stdout: '', stderr: '' });
  };
  return Object.assign(runner, { calls });
}

const exited = (code: number, stdout = '', stderr = ''): RunResult => ({ kind: 'exited', code, stdout, stderr });

describe('breezeToolchain', () => {
  it('reads the pinned toolchain', () => {
    expect(breezeToolchain(codeProofCheckout())).toBe('leanprover/lean4:v4.35.0');
    expect(breezeToolchain('/nonexistent')).toBeUndefined();
  });
});

describe('breezeChecker', () => {
  it('is unavailable without a checkout or without Lean', async () => {
    expect(await breezeChecker('/nonexistent').check('/x/Verify.lean')).toEqual({
      kind: 'unavailable',
      reason: 'no Breeze checker at /nonexistent/bin/breeze_check.py',
    });
    const run = fakeRunner({});
    const checker = breezeChecker(codeProofCheckout(), run);
    expect(await checker.check('/x/Verify.lean')).toEqual({
      kind: 'unavailable',
      reason: 'Lean (lake) is not ready: lake is not installed; install it with elan',
    });
    expect(await checker.check('/y/Verify.lean')).toMatchObject({ kind: 'unavailable' });
    expect(run.calls).toEqual(['lake --version in lean']);
  });

  it('runs the checker and reads its verdict', async () => {
    const run = fakeRunner({ lake: exited(0), python3: exited(0, 'breeze-check: PASS f_ok (wp proof)\n') });
    expect(await breezeChecker(codeProofCheckout(), run).check('/x/Verify.lean')).toEqual({ kind: 'passed', theorem: 'f_ok', verdict: 'proof' });
    expect(run.calls).toEqual(['lake --version in lean', 'python3 breeze_check.py Verify.lean in breeze']);
  });

  it('reports usage errors and a checker that cannot start', async () => {
    const usage = fakeRunner({ lake: exited(0), python3: exited(2, '', 'usage: breeze_check.py') });
    expect(await breezeChecker(codeProofCheckout(), usage).check('/x')).toEqual({ kind: 'failed', reason: 'usage: breeze_check.py' });
    const usageOut = fakeRunner({ lake: exited(0), python3: exited(2, 'bad file') });
    expect(await breezeChecker(codeProofCheckout(), usageOut).check('/x')).toEqual({ kind: 'failed', reason: 'bad file' });
    const missing = fakeRunner({ lake: exited(0) });
    expect(await breezeChecker(codeProofCheckout(), missing).check('/x')).toEqual({
      kind: 'unavailable',
      reason: 'breeze_check.py could not run: python3 is not installed',
    });
    const reasons = await Promise.all(
      [exited(1, '', 'error: no default toolchain configured\nmore'), exited(1, 'on stdout'), exited(3)].map(async (lake) => {
        const outcome = await breezeChecker(codeProofCheckout(), fakeRunner({ lake })).check('/x');
        return outcome.kind === 'unavailable' ? outcome.reason : outcome.kind;
      }),
    );
    expect(reasons).toEqual([
      'Lean (lake) is not ready: error: no default toolchain configured; install it with elan',
      'Lean (lake) is not ready: on stdout; install it with elan',
      'Lean (lake) is not ready: exit code 3; install it with elan',
    ]);
  });
});

describe('the pass cache', () => {
  /** A Verify.lean and its ledger in a fresh folder, and a cache folder beside them. */
  function evidence(): { file: string; cache: string } {
    const dir = mkdtempSync(join(tmpdir(), 'leadline-recheck-'));
    writeFileSync(join(dir, 'Verify.lean'), 'theorem f_ok : True := trivial\n');
    writeFileSync(join(dir, 'LEDGER.md'), `frozen: ${'a'.repeat(64)}\n`);
    return { file: join(dir, 'Verify.lean'), cache: join(dir, 'cache') };
  }

  it('names the ledger the checker reads beside each Verify file', () => {
    expect(ledgerOf('/e/Verify.lean')).toBe('/e/LEDGER.md');
    expect(ledgerOf('/e/Verify_wp.lean')).toBe('/e/LEDGER_wp.md');
    expect(ledgerOf('/e/Verify_sc.lean')).toBe('/e/LEDGER_sc.md');
  });

  it('keys a pass by the file, its ledger, the code-proof commit and the toolchain', () => {
    const { file } = evidence();
    const key = recheckKey(file, 'c1', 'v4.35.0');
    expect(key).toMatch(/^[0-9a-f]{64}$/u);
    expect(recheckKey(file, 'c1', 'v4.35.0')).toBe(key);
    expect(recheckKey(file, 'c2', 'v4.35.0')).not.toBe(key);
    expect(recheckKey(file, 'c1', 'v4.36.0')).not.toBe(key);
    writeFileSync(ledgerOf(file), `frozen: ${'b'.repeat(64)}\n`);
    const ledgerChanged = recheckKey(file, 'c1', 'v4.35.0');
    expect(ledgerChanged).not.toBe(key);
    writeFileSync(file, 'theorem f_ok : True := by trivial\n');
    expect(recheckKey(file, 'c1', 'v4.35.0')).not.toBe(ledgerChanged);
    expect(recheckKey('/nonexistent/Verify.lean', 'c1', 'v4.35.0')).toMatch(/^[0-9a-f]{64}$/u);
  });

  it('remembers a pass and does not run the same check again', async () => {
    const { file, cache } = evidence();
    const run = fakeRunner({ lake: exited(0), python3: exited(0, 'breeze-check: PASS f_ok (wp proof)\n') });
    const checker = breezeChecker(codeProofCheckout(), run, { dir: cache, codeProofCommit: 'c1' });
    expect(await checker.check(file)).toEqual({ kind: 'passed', theorem: 'f_ok', verdict: 'proof' });
    expect(await checker.check(file)).toEqual({ kind: 'passed', theorem: 'f_ok', verdict: 'proof', cached: true });
    const other = breezeChecker(codeProofCheckout(), run, { dir: cache, codeProofCommit: 'c2' });
    expect(await other.check(file)).toEqual({ kind: 'passed', theorem: 'f_ok', verdict: 'proof' });
    expect(run.calls.filter((c) => c.startsWith('python3'))).toHaveLength(2);
  });

  it('does not remember failures, and treats a damaged or unwritable cache as a miss', async () => {
    const { file, cache } = evidence();
    const failing = fakeRunner({ lake: exited(0), python3: exited(1, 'breeze-check: FAIL audit: sorry\n') });
    const checker = breezeChecker(codeProofCheckout(), failing, { dir: cache, codeProofCommit: 'c1' });
    await checker.check(file);
    expect(await checker.check(file)).toEqual({ kind: 'failed', reason: 'audit: sorry' });
    expect(failing.calls.filter((c) => c.startsWith('python3'))).toHaveLength(2);
    const pass = fakeRunner({ lake: exited(0), python3: exited(0, 'breeze-check: PASS f_ok (wp proof)\n') });
    const breeze = codeProofCheckout();
    const entry = join(cache, `${recheckKey(file, 'c1', 'leanprover/lean4:v4.35.0')}.json`);
    mkdirSync(cache, { recursive: true });
    for (const damaged of ['not json', '{"theorem":"f_ok","verdict":"maybe"}', '{"verdict":"proof"}']) {
      writeFileSync(entry, damaged);
      expect(await breezeChecker(breeze, pass, { dir: cache, codeProofCommit: 'c1' }).check(file)).not.toHaveProperty('cached');
    }
    const blocked = join(cache, 'blocked');
    writeFileSync(blocked, 'a file where the cache folder would be');
    const unwritable = breezeChecker(breeze, pass, { dir: join(blocked, 'rechecks'), codeProofCommit: 'c1' });
    expect(await unwritable.check(file)).toEqual({ kind: 'passed', theorem: 'f_ok', verdict: 'proof' });
    expect(await unwritable.check(file)).toEqual({ kind: 'passed', theorem: 'f_ok', verdict: 'proof' });
  });
});

describe('breezeDifftest', () => {
  /** An evidence folder with a copy of `fee.py` and a difftest that passes only on code saying `good`. */
  function evidence(copy = 'good'): { dir: string; live: string; root: string } {
    const root = mkdtempSync(join(tmpdir(), 'leadline-difftest-test-'));
    const dir = join(root, '.leadline', 'evidence', 'fee', 'rule');
    mkdirSync(join(dir, 'difftest'), { recursive: true });
    writeFileSync(join(dir, 'fee.py'), `${copy}\n`);
    writeFileSync(
      join(dir, 'difftest', 'run.sh'),
      [
        'here=$(cd "$(dirname "$0")" && pwd)',
        // Breeze's own examples reach lean/ and bin/ three folders up; Leadline's use $BREEZE.
        'test -d "$here/../../../lean" && test "$BREEZE/lean" -ef "$here/../../../lean" || { echo "no lean"; exit 2; }',
        'test -n "$LEADLINE_REPO" || exit 2',
        'grep -q good "$here/../fee.py" && { echo "difftest fee: 3 agreed"; exit 0; }',
        'echo "difftest fee: 1 agreed, 2 disagreed"; exit 1',
      ].join('\n'),
    );
    const live = join(root, 'src', 'fee.py');
    mkdirSync(dirname(live), { recursive: true });
    writeFileSync(live, 'good\n');
    return { dir, live, root };
  }

  it('maps run.sh exit codes', () => {
    const out = (code: number, stdout: string): RunResult => exited(code, stdout);
    expect(difftestOutcome(out(0, 'difftest f: 3 agreed\n'))).toEqual({ kind: 'agreed' });
    expect(difftestOutcome(out(1, '  disagree [1]\ndifftest f: 2 agreed, 1 disagreed\n'))).toEqual({ kind: 'disagreed', detail: 'difftest f: 2 agreed, 1 disagreed' });
    expect(difftestOutcome(exited(1, 'difftest f: 2 agreed, 1 disagreed\n', '  disagree [1]] native,1 lean,2\n'))).toEqual({
      kind: 'disagreed',
      detail: 'difftest f: 2 agreed, 1 disagreed',
    });
    expect(difftestOutcome(out(3, 'difftest f: not checkable here (no ASan)\n'))).toEqual({ kind: 'not-checkable', reason: 'difftest f: not checkable here (no ASan)' });
    expect(difftestOutcome(exited(2, '', 'lake: not found\n'))).toEqual({ kind: 'failed', reason: 'difftest/run.sh exited 2: lake: not found' });
    expect(difftestOutcome(exited(127))).toEqual({ kind: 'failed', reason: 'difftest/run.sh exited 127: no output' });
    expect(difftestOutcome({ kind: 'failed', reason: 'timed out after 5 ms', stdout: '', stderr: '' })).toEqual({
      kind: 'failed',
      reason: 'difftest/run.sh did not finish: timed out after 5 ms',
    });
  });

  it('runs the test against the live code, laid out as Breeze expects', async () => {
    const breeze = codeProofCheckout();
    const { dir, live, root } = evidence('bad');
    expect(await breezeDifftest(breeze).run(dir, root, [live])).toEqual({ kind: 'agreed' });
    writeFileSync(live, 'broken\n');
    expect(await breezeDifftest(breeze).run(dir, root, [live])).toEqual({ kind: 'disagreed', detail: 'difftest fee: 1 agreed, 2 disagreed' });
    expect(readFileSync(join(dir, 'fee.py'), 'utf8')).toBe('bad\n');
    expect(await breezeDifftest(breeze).run(dir, root, [])).toEqual({ kind: 'disagreed', detail: 'difftest fee: 1 agreed, 2 disagreed' });
    expect(await breezeDifftest('/nonexistent').run(join(root, 'src'), root, [live])).toEqual({ kind: 'none' });
  });

  it('remembers an agreement until the test, the live code or the code-proof commit changes', async () => {
    const { dir, live, root } = evidence();
    const cache = { dir: join(root, 'cache'), codeProofCommit: 'c1' };
    const run = fakeRunner({ bash: exited(0, 'difftest fee: 3 agreed\n') });
    const tester = breezeDifftest(codeProofCheckout(), run, cache);
    expect(await tester.run(dir, root, [live])).toEqual({ kind: 'agreed' });
    expect(await tester.run(dir, root, [live])).toEqual({ kind: 'agreed', cached: true });
    writeFileSync(live, 'good, edited\n');
    expect(await tester.run(dir, root, [live])).toEqual({ kind: 'agreed' });
    expect(await breezeDifftest(codeProofCheckout(), run, { ...cache, codeProofCommit: 'c2' }).run(dir, root, [live])).toEqual({ kind: 'agreed' });
    writeFileSync(join(dir, 'difftest', 'cases.txt'), '1\n');
    expect(await tester.run(dir, root, [live, join(root, 'gone.py')])).toEqual({ kind: 'agreed' });
    expect(run.calls).toHaveLength(4);
    const failing = fakeRunner({ bash: exited(1, 'difftest fee: 0 agreed, 3 disagreed\n') });
    const strict = breezeDifftest(codeProofCheckout(), failing, { ...cache, codeProofCommit: 'c3' });
    await strict.run(dir, root, [live]);
    expect(await strict.run(dir, root, [live])).toMatchObject({ kind: 'disagreed' });
  });
});

describe('breezeReplay', () => {
  it.each([
    [exited(0, 'breeze-replay: REPRODUCED\n'), { kind: 'reproduced' }],
    [exited(1, 'breeze-replay: NOT REPRODUCED\n'), { kind: 'not-reproduced' }],
    [exited(3, 'replay.c: NOT RUN\nbreeze-replay: NOT RUN (no valgrind)\n'), { kind: 'not-run', reason: 'breeze-replay: NOT RUN (no valgrind)' }],
    [exited(4, 'breeze-replay: ERROR (see above)'), { kind: 'error', reason: 'breeze-replay: ERROR (see above)' }],
    [exited(2, '', 'usage'), { kind: 'error', reason: 'usage' }],
  ])('maps %j', async (result, expected) => {
    expect(await breezeReplay(codeProofCheckout(), '/run', fakeRunner({ python3: result }))).toEqual(expected);
  });

  it('reports a missing checkout or interpreter', async () => {
    expect(await breezeReplay('/nonexistent', '/run')).toEqual({ kind: 'not-run', reason: 'no Breeze replay tool at /nonexistent/bin/breeze_replay.py' });
    expect(await breezeReplay(codeProofCheckout(), '/run', fakeRunner({}))).toEqual({
      kind: 'error',
      reason: 'breeze_replay.py could not run: python3 is not installed',
    });
  });
});
