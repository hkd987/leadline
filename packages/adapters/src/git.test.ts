import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { describe, expect, it } from 'vitest';
import { nodeGit } from './git.ts';
import type { RunResult } from './process.ts';

function repo(): string {
  const root = mkdtempSync(join(tmpdir(), 'leadline-git-'));
  const git = (...args: string[]) => execFileSync('git', args, { cwd: root, stdio: 'pipe' });
  git('init', '-q', '-b', 'main');
  git('config', 'user.email', 'test@example.com');
  git('config', 'user.name', 'Test');
  writeFileSync(join(root, 'a.ts'), 'a');
  writeFileSync(join(root, 'b.ts'), 'b');
  git('add', '.');
  git('commit', '-q', '-m', 'init');
  return root;
}

describe('nodeGit', () => {
  it('lists changed and untracked files since a ref', async () => {
    const root = repo();
    writeFileSync(join(root, 'b.ts'), 'changed');
    writeFileSync(join(root, 'c.ts'), 'new');
    expect(await nodeGit(root).changedFiles('HEAD')).toEqual({ ok: true, value: ['b.ts', 'c.ts'] });
  });

  it('reports a bad ref and refuses option-like refs', async () => {
    const result = await nodeGit(repo()).changedFiles('no-such-ref');
    expect(!result.ok && result.error).toMatch(/^git diff --name-only --relative no-such-ref --: fatal:/u);
    expect(await nodeGit(repo()).changedFiles('--output=x')).toEqual({ ok: false, error: '"--output=x" is not a git ref' });
  });

  it('reads the commit checked out at the top of a checkout, and nothing elsewhere', async () => {
    const root = repo();
    const head = execFileSync('git', ['rev-parse', 'HEAD'], { cwd: root, encoding: 'utf8' }).trim();
    expect(await nodeGit(root).head()).toBe(head);
    mkdirSync(join(root, 'vendored'));
    expect(await nodeGit(join(root, 'vendored')).head()).toBeUndefined();
    expect(await nodeGit(mkdtempSync(join(tmpdir(), 'leadline-nogit-'))).head()).toBeUndefined();
  });

  it('reports git failing to start, at either step', async () => {
    const failed: RunResult = { kind: 'failed', reason: 'git is not installed', stdout: '', stderr: '' };
    expect(await nodeGit('/', () => Promise.resolve(failed)).changedFiles('HEAD')).toEqual({
      ok: false,
      error: 'git diff --name-only --relative HEAD --: git is not installed',
    });
    let calls = 0;
    const secondFails = () => Promise.resolve(calls++ === 0 ? ({ kind: 'exited', code: 0, stdout: 'a\n', stderr: '' } as const) : failed);
    expect(await nodeGit('/', secondFails).changedFiles('HEAD')).toEqual({
      ok: false,
      error: 'git ls-files --others --exclude-standard: git is not installed',
    });
  });
});
