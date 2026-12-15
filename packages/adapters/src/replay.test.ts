import { mkdirSync, mkdtempSync, readdirSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { describe, expect, it } from 'vitest';
import type { Runner } from './process.ts';
import { runProcess } from './process.ts';
import { combine, replayRunner } from './replay.ts';

function evidence(files: Record<string, string>): string {
  const dir = mkdtempSync(join(tmpdir(), 'leadline-evidence-'));
  for (const [name, text] of Object.entries(files)) {
    writeFileSync(join(dir, name), text);
  }
  return dir;
}

const noCheckout = '/nonexistent-code-proof';

describe('replayRunner with TypeScript', () => {
  it('reports a reproduced bug (exit 42) and leaves the evidence untouched', async () => {
    const dir = evidence({
      'fee.ts': 'export function fee(b: number): number { return b < 0 ? b : b / 100; }\n',
      'replay.ts':
        "import { fee } from './fee.ts';\nimport { writeFileSync } from 'node:fs';\nwriteFileSync('scratch.txt', 'x');\nprocess.exit(fee(-1) < 0 && process.env.LEADLINE_REPO === '/repo' ? 42 : 0);\n",
    });
    expect(await replayRunner(noCheckout).replay(dir, '/repo')).toEqual({ kind: 'reproduced' });
    expect(readdirSync(dir).sort()).toEqual(['fee.ts', 'replay.ts']);
  });

  it('reports not reproduced (exit 0) and errors (other exits)', async () => {
    expect(await replayRunner(noCheckout).replay(evidence({ 'replay.mjs': 'process.exit(0);' }), '/repo')).toEqual({ kind: 'not-reproduced' });
    const error = await replayRunner(noCheckout).replay(evidence({ 'replay.mjs': 'console.error("boom"); process.exit(3);' }), '/repo');
    expect(error).toEqual({ kind: 'error', reason: 'replay.mjs exited 3, not 42 or 0: boom' });
  });
});

describe('replayRunner with Java', () => {
  it('compiles and runs Replay.java', async () => {
    const dir = evidence({
      'Fee.java': 'public class Fee { static long fee(long b) { return b < 0 ? b : b / 100; } }\n',
      'Replay.java': 'public class Replay { public static void main(String[] a) { System.exit(Fee.fee(-1) < 0 ? 42 : 0); } }\n',
    });
    expect(await replayRunner(noCheckout).replay(dir, '/repo')).toEqual({ kind: 'reproduced' });
  }, 60_000);

  it('reports a compile failure', async () => {
    const result = await replayRunner(noCheckout).replay(evidence({ 'Replay.java': 'class Replay { nope }' }), '/repo');
    expect(result.kind === 'error' && result.reason).toMatch(/^javac failed: /u);
  }, 60_000);

  it('reports javac that cannot start', async () => {
    const run: Runner = (command, args, options) =>
      command === 'javac' ? Promise.resolve({ kind: 'failed', reason: 'javac is not installed', stdout: '', stderr: '' }) : runProcess(command, args, options);
    expect(await replayRunner(noCheckout, run).replay(evidence({ 'Replay.java': '' }), '/repo')).toEqual({
      kind: 'error',
      reason: 'javac failed: javac is not installed',
    });
  });
});

describe('replayRunner with Breeze replays', () => {
  it('delegates Python, C and Rust replays to breeze_replay.py', async () => {
    const checkout = mkdtempSync(join(tmpdir(), 'leadline-breeze-'));
    mkdirSync(join(checkout, 'bin'), { recursive: true });
    writeFileSync(join(checkout, 'bin', 'breeze_replay.py'), 'import sys\nprint("breeze-replay: NOT REPRODUCED")\nsys.exit(1)\n');
    const dir = evidence({ 'replay.py': 'raise SystemExit(42)', 'replay.mjs': 'process.exit(42);' });
    expect(await replayRunner(checkout).replay(dir, '/repo')).toEqual({ kind: 'reproduced' });
    expect(await replayRunner(checkout).replay(evidence({ 'replay.py': '' }), '/repo')).toEqual({ kind: 'not-reproduced' });
  });
});

describe('combine and empty evidence', () => {
  it('reports when there is nothing to replay', async () => {
    expect(await replayRunner(noCheckout).replay(evidence({ 'REPORT.md': '' }), '/repo')).toEqual({ kind: 'not-run', reason: 'no replay script in the evidence' });
  });

  it('follows Breeze precedence', () => {
    const notRun = { kind: 'not-run', reason: 'r' } as const;
    const error = { kind: 'error', reason: 'e' } as const;
    expect(combine([{ kind: 'not-reproduced' }, notRun])).toEqual(notRun);
    expect(combine([notRun, error])).toEqual(error);
    expect(combine([error, { kind: 'reproduced' }])).toEqual({ kind: 'reproduced' });
    expect(combine([{ kind: 'not-reproduced' }])).toEqual({ kind: 'not-reproduced' });
  });

  it('reports a replay that cannot start', async () => {
    const run: Runner = () => Promise.resolve({ kind: 'failed', reason: 'node is not installed', stdout: '', stderr: '' });
    expect(await replayRunner(noCheckout, run).replay(evidence({ 'replay.ts': '' }), '/repo')).toEqual({
      kind: 'error',
      reason: 'replay.ts: node is not installed',
    });
  });
});
