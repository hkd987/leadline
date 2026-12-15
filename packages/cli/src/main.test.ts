import { describe, expect, it } from 'vitest';
import { main, VERSION } from './main.ts';

function capture() {
  const out: string[] = [];
  const err: string[] = [];
  return { out, err, output: { out: (t: string) => out.push(t), err: (t: string) => err.push(t) } };
}

describe('main', () => {
  it('prints help and exits 0', async () => {
    const io = capture();
    expect(await main([], { output: io.output })).toBe(0);
    expect(io.out.join('')).toContain('Commands:');
  });

  it('prints the version', async () => {
    const io = capture();
    expect(await main(['--version'], { output: io.output })).toBe(0);
    expect(io.out).toEqual([VERSION]);
  });

  it('exits 2 on a usage error', async () => {
    const io = capture();
    expect(await main(['nope'], { output: io.output })).toBe(2);
    expect(io.err).toEqual(['Unknown command "nope". Run "leadline --help" for the list.']);
  });

  it('exits 2 for commands that are not built yet', async () => {
    const io = capture();
    expect(await main(['status'], { output: io.output })).toBe(2);
  });
});
