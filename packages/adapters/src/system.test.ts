import { PassThrough } from 'node:stream';
import { describe, expect, it } from 'vitest';
import { cpuCount, nodeHasher, streamOutput, systemClock } from './system.ts';

describe('system adapters', () => {
  it('hashes UTF-8 text with sha256', () => {
    expect(nodeHasher.sha256('abc')).toBe('sha256:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad');
    expect(nodeHasher.sha256('é')).not.toBe(nodeHasher.sha256('e'));
  });

  it('reads the clock as ISO 8601 UTC', () => {
    expect(cpuCount()).toBeGreaterThanOrEqual(1);
    expect(systemClock.now()).toMatch(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{3}Z$/u);
  });

  it('writes lines to the given streams', () => {
    const out = new PassThrough();
    const err = new PassThrough();
    const output = streamOutput(out, err);
    output.out('one');
    output.out('two\n');
    output.err('bad');
    output.err('worse\n');
    expect(String(out.read())).toBe('one\ntwo\n');
    expect(String(err.read())).toBe('bad\nworse\n');
  });
});
