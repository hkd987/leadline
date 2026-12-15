import { describe, expect, it } from 'vitest';
import { parseArgs } from './args.ts';
import { COMMANDS } from './commands.ts';

const parse = (...argv: string[]) => parseArgs(argv, COMMANDS);

describe('parseArgs', () => {
  it.each([[[]], [['--help']], [['-h']], [['help']], [['help', 'nope']]])('shows general help for %j', (argv) => {
    expect(parse(...argv)).toEqual({ ok: true, value: { kind: 'help' } });
  });

  it('shows command help', () => {
    expect(parse('help', 'plan')).toMatchObject({ ok: true, value: { kind: 'help', command: { name: 'plan' } } });
    expect(parse('verify', '--help')).toMatchObject({ ok: true, value: { kind: 'help', command: { name: 'verify' } } });
    expect(parse('verify', '-h')).toMatchObject({ ok: true, value: { kind: 'help', command: { name: 'verify' } } });
  });

  it.each([['--version'], ['-v']])('shows the version for %s', (flag) => {
    expect(parse(flag)).toEqual({ ok: true, value: { kind: 'version' } });
  });

  it('parses positionals and both flag forms', () => {
    const result = parse('record', 'run-dir', '--rule', 'f#r', '--json', '--duration=12');
    expect(result.ok).toBe(true);
    if (result.ok && result.value.kind === 'run') {
      expect(result.value.command.name).toBe('record');
      expect(result.value.positionals).toEqual(['run-dir']);
      expect([...result.value.flags]).toEqual([['rule', 'f#r'], ['json', 'true'], ['duration', '12']]);
    }
  });

  it.each([
    [['frobnicate'], 'Unknown command "frobnicate". Run "leadline --help" for the list.'],
    [['plan', '--nope'], 'Unknown flag --nope for "leadline plan".'],
    [['plan', '--json=yes'], 'Flag --json takes no value.'],
    [['plan', '--since'], 'Flag --since needs a value <ref>.'],
    [['plan', '--since', '--json'], 'Flag --since needs a value <ref>.'],
    [['plan', '--since='], 'Flag --since needs a value <ref>.'],
    [['plan', 'extra'], '"leadline plan" takes no arguments; got extra.'],
    [['record'], '"leadline record" takes <breeze-run-dir>; got none.'],
  ])('rejects %j', (argv, message) => {
    expect(parse(...argv)).toEqual({ ok: false, error: message });
  });
});
