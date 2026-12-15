import { describe, expect, it } from 'vitest';
import { runProcess } from './process.ts';

const opts = { cwd: process.cwd(), timeoutMs: 10_000 };

describe('runProcess', () => {
  it('captures output and exit codes', async () => {
    expect(await runProcess('node', ['-e', 'process.stdout.write("hi")'], opts)).toEqual({ kind: 'exited', code: 0, stdout: 'hi', stderr: '' });
    expect(await runProcess('node', ['-e', 'process.stderr.write("no"); process.exit(42)'], opts)).toEqual({
      kind: 'exited',
      code: 42,
      stdout: '',
      stderr: 'no',
    });
  });

  it('passes extra environment variables', async () => {
    const result = await runProcess('node', ['-e', 'process.stdout.write(process.env.LEADLINE_X)'], { ...opts, env: { LEADLINE_X: 'y' } });
    expect(result).toMatchObject({ kind: 'exited', stdout: 'y' });
  });

  it('turns a missing program, a timeout and a signal into failures', async () => {
    expect(await runProcess('leadline-no-such-program', [], opts)).toMatchObject({ kind: 'failed', reason: 'leadline-no-such-program is not installed' });
    expect(await runProcess('node', ['-e', 'setTimeout(() => {}, 5000)'], { ...opts, timeoutMs: 100 })).toMatchObject({
      kind: 'failed',
      reason: 'timed out after 100 ms',
    });
    const killed = await runProcess('node', ['-e', 'process.kill(process.pid, "SIGTERM")'], opts);
    expect(killed.kind).toBe('failed');
  });
});
