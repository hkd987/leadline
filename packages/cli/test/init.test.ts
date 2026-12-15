import { mkdirSync } from 'node:fs';
import { join } from 'node:path';
import { describe, expect, it } from 'vitest';
import { CODE_PROOF_COMMIT } from '../src/commands.ts';
import { harness } from './harness.ts';

describe('leadline init', () => {
  it('writes a TypeScript config pinned to the tested code-proof commit, and the .leadline README', async () => {
    const h = harness();
    const r = await h.run('init');
    expect(r).toMatchObject({ code: 0, err: '' });
    expect(r.out).toContain('Wrote leadline.json for typescript and .leadline/README.md.');
    const config = JSON.parse(h.read('leadline.json')) as { domain: object; codeProof: { commit: string } };
    expect(config.domain).toEqual({ typescript: ['src/domain/**/*.ts'] });
    expect(config.codeProof.commit).toBe(CODE_PROOF_COMMIT);
    expect(h.read('.leadline/README.md')).toContain('rule proved on model (Breeze)');
  });

  it('takes several languages, deduplicated, and a commit', async () => {
    const h = harness();
    const commit = 'a'.repeat(40);
    expect((await h.run('init', '--languages', 'java, python,java', '--code-proof-commit', commit)).code).toBe(0);
    const config = JSON.parse(h.read('leadline.json')) as { domain: object; codeProof: { commit: string } };
    expect(Object.keys(config.domain)).toEqual(['java', 'python']);
    expect(config.codeProof.commit).toBe(commit);
  });

  it('rejects unknown languages and short commits', async () => {
    const h = harness();
    expect(await h.run('init', '--languages', 'typescript,cobol')).toMatchObject({
      code: 2,
      err: '--languages takes a comma-separated list of typescript, java, python; got "typescript,cobol".',
    });
    expect(await h.run('init', '--code-proof-commit', 'abc123')).toMatchObject({
      code: 2,
      err: '--code-proof-commit needs a full 40-character commit sha; got "abc123".',
    });
  });

  it('refuses to overwrite a config without --force, and keeps an existing README', async () => {
    const h = harness();
    h.write('.leadline/README.md', 'ours\n');
    expect((await h.run('init')).code).toBe(0);
    expect(await h.run('init')).toMatchObject({ code: 2, err: 'leadline.json already exists. Pass --force to overwrite it.' });
    expect((await h.run('init', '--force', '--languages', 'python')).code).toBe(0);
    expect(h.read('leadline.json')).toContain('python');
    expect(h.read('.leadline/README.md')).toBe('ours\n');
  });

  it('exits 2 when it cannot write', async () => {
    const h = harness();
    mkdirSync(join(h.root, 'leadline.json'));
    const r = await h.run('init', '--force');
    expect(r.code).toBe(2);
    expect(r.err).toMatch(/^Cannot write leadline.json: /u);
  });
});
