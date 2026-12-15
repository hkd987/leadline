import { describe, expect, it } from 'vitest';
import { handlerFor, VERSION } from './main.ts';
import { COMMANDS } from './commands.ts';
import { harness } from '../test/harness.ts';

describe('main', () => {
  it('prints help and exits 0', async () => {
    const r = await harness().run();
    expect(r.code).toBe(0);
    expect(r.out).toContain('Commands:');
  });

  it('prints the version', async () => {
    expect((await harness().run('--version')).out).toBe(VERSION);
  });

  it('exits 2 on a usage error', async () => {
    expect(await harness().run('nope')).toMatchObject({ code: 2, err: 'Unknown command "nope". Run "leadline --help" for the list.' });
  });

  it('has a handler for every command', async () => {
    const h = harness();
    const command = { name: 'nope', args: [], summary: '', flags: [] };
    expect(await handlerFor('nope')({ command, positionals: [], flags: new Map() }, h.deps)).toBe(2);
    expect(COMMANDS.map((c) => handlerFor(c.name) === handlerFor('nope'))).not.toContain(true);
  });
});
