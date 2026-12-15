import { mkdtempSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { describe, expect, it } from 'vitest';
import { systemDeps } from './wiring.ts';

describe('systemDeps', () => {
  it('wires the real adapters', async () => {
    const dir = mkdtempSync(join(tmpdir(), 'leadline-wiring-'));
    const deps = systemDeps(dir, {}, { out: () => undefined, err: () => undefined });
    expect((await deps.indexer()).ok).toBe(true);
    expect((await deps.git(dir).changedFiles('-x')).ok).toBe(false);
    expect(await deps.checker(dir).check(join(dir, 'Verify.lean'))).toMatchObject({ kind: 'unavailable' });
    expect(await deps.replayer(dir).replay(dir, dir)).toMatchObject({ kind: 'not-run' });
    expect(await deps.difftester(dir).run(dir, dir, [])).toEqual({ kind: 'none' });
  });
});
