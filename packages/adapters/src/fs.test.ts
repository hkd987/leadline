import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { describe, expect, it } from 'vitest';
import { listFiles, nodeFileSystem, picomatchMatcher } from './fs.ts';

function tree(files: Record<string, string>): string {
  const root = mkdtempSync(join(tmpdir(), 'leadline-fs-'));
  for (const [name, text] of Object.entries(files)) {
    mkdirSync(join(root, name, '..'), { recursive: true });
    writeFileSync(join(root, name), text);
  }
  return root;
}

describe('nodeFileSystem', () => {
  it('reads, writes into new folders, and checks existence', async () => {
    const root = tree({ 'a.txt': 'hello' });
    const fs = nodeFileSystem(root);
    expect(await fs.readText('a.txt')).toEqual({ ok: true, value: 'hello' });
    expect(await fs.readText('missing.txt')).toEqual({ ok: false, error: { path: 'missing.txt', message: 'no such file' } });
    expect(await fs.writeText('deep/dir/b.txt', 'b')).toEqual({ ok: true, value: undefined });
    expect(readFileSync(join(root, 'deep/dir/b.txt'), 'utf8')).toBe('b');
    expect(await fs.exists('deep/dir/b.txt')).toBe(true);
    expect(await fs.exists('nope')).toBe(false);
    expect(fs.absolute('a.txt')).toBe(join(root, 'a.txt'));
  });

  it('reports other I/O errors', async () => {
    const fs = nodeFileSystem(tree({ 'file.txt': 'x' }));
    const written = await fs.writeText('file.txt/child.txt', 'x');
    expect(written.ok).toBe(false);
    const read = await fs.readText('file.txt/child.txt');
    expect(!read.ok && read.error.message).not.toBe('');
    const dir = await fs.readText('.');
    expect(!dir.ok && dir.error.message).toMatch(/EISDIR/u);
  });

  it('globs sorted paths and skips node_modules', async () => {
    const fs = nodeFileSystem(tree({ 'b/x.ts': '', 'a/y.ts': '', 'node_modules/z.ts': '', 'a/w.md': '' }));
    expect(await fs.glob(['**/*.ts'])).toEqual(['a/y.ts', 'b/x.ts']);
  });

  it('replaces a folder with the kept files of another', async () => {
    const root = tree({ 'run/REPORT.md': 'r', 'run/sub/a.lean': 'l', 'run/a.out': 'bin', 'dest/old.md': 'old' });
    const fs = nodeFileSystem(root);
    expect(await fs.replaceDir('run', 'dest', (f) => !f.endsWith('.out'))).toEqual({ ok: true, value: ['REPORT.md', 'sub/a.lean'] });
    expect(listFiles(join(root, 'dest'))).toEqual(['REPORT.md', 'sub/a.lean']);
  });

  it('refuses a destination that is the source, inside it, or around it, and leaves both alone', async () => {
    const root = tree({ 'ev/a/REPORT.md': 'r', 'ev/a/sub/x.md': 'x' });
    const fs = nodeFileSystem(root);
    expect(await fs.replaceDir('ev/a', 'ev/a', () => true)).toEqual({ ok: false, error: { path: 'ev/a', message: 'overlaps ev/a, which it would replace' } });
    expect((await fs.replaceDir('ev/a', 'ev/a/sub', () => true)).ok).toBe(false);
    expect((await fs.replaceDir('ev/a/sub', 'ev', () => true)).ok).toBe(false);
    expect(listFiles(join(root, 'ev'))).toEqual(['a/REPORT.md', 'a/sub/x.md']);
    expect((await fs.replaceDir('ev/a/sub', 'ev/ab', () => true)).ok).toBe(true);
  });

  it('refuses to copy from a file or a missing folder', async () => {
    const fs = nodeFileSystem(tree({ 'f.txt': '' }));
    expect(await fs.replaceDir('f.txt', 'dest', () => true)).toEqual({ ok: false, error: { path: 'f.txt', message: 'not a directory' } });
    expect(await fs.replaceDir('missing', 'dest', () => true)).toEqual({ ok: false, error: { path: 'missing', message: 'no such file' } });
  });
});

describe('picomatchMatcher', () => {
  it('matches any of the globs', () => {
    expect(picomatchMatcher.matches('src/domain/fee.ts', ['src/domain/**/*.ts'])).toBe(true);
    expect(picomatchMatcher.matches('src/adapters/db.ts', ['src/domain/**/*.ts', 'lib/**'])).toBe(false);
  });

  it('honors ! exclusions, as the file system glob does', () => {
    const globs = ['src/**/*.ts', '!**/*.test.ts'];
    expect(picomatchMatcher.matches('src/fee.ts', globs)).toBe(true);
    expect(picomatchMatcher.matches('src/fee.test.ts', globs)).toBe(false);
    expect(picomatchMatcher.matches('lib/fee.ts', globs)).toBe(false);
    expect(picomatchMatcher.matches('lib/fee.ts', ['!**/*.test.ts'])).toBe(false);
  });
});
