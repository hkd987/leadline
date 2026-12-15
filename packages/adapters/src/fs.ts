import { cpSync, existsSync, mkdirSync, readdirSync, rmSync, statSync } from 'node:fs';
import { mkdir, readFile, writeFile } from 'node:fs/promises';
import { dirname, join, relative, resolve, sep } from 'node:path';
import type { Result } from '@leadline/core';
import { err, ok } from '@leadline/core';
import type { FileSystem, GlobMatcher, IoError } from '@leadline/ports';
import picomatch from 'picomatch';
import { glob } from 'tinyglobby';

const toPosix = (path: string): string => path.split(sep).join('/');

function ioError(path: string, e: unknown): IoError {
  const code = (e as { code?: unknown }).code;
  return { path, message: code === 'ENOENT' ? 'no such file' : String(e) };
}

/** Every file under `dir`, relative to it, with `/` separators, sorted. */
export function listFiles(dir: string): readonly string[] {
  return readdirSync(dir, { recursive: true, withFileTypes: true })
    .filter((d) => d.isFile())
    .map((d) => toPosix(relative(dir, join(d.parentPath, d.name))))
    .sort();
}

/** The real file system, with paths relative to `root`. */
export function nodeFileSystem(root: string): FileSystem {
  const at = (path: string): string => resolve(root, path);
  return {
    async readText(path): Promise<Result<string, IoError>> {
      try {
        return ok(await readFile(at(path), 'utf8'));
      } catch (e) {
        return err(ioError(path, e));
      }
    },
    async writeText(path, text): Promise<Result<undefined, IoError>> {
      try {
        await mkdir(dirname(at(path)), { recursive: true });
        await writeFile(at(path), text, 'utf8');
        return ok(undefined);
      } catch (e) {
        return err(ioError(path, e));
      }
    },
    exists: (path) => Promise.resolve(existsSync(at(path))),
    async glob(patterns) {
      const found = await glob([...patterns], { cwd: root, onlyFiles: true, ignore: ['**/node_modules/**', '**/.git/**'] });
      return found.map(toPosix).sort();
    },
    replaceDir(from, to, keep): Promise<Result<readonly string[], IoError>> {
      try {
        const source = at(from);
        if (!statSync(source).isDirectory()) {
          return Promise.resolve(err({ path: from, message: 'not a directory' }));
        }
        const target = at(to);
        const within = (a: string, b: string): boolean => `${a}/`.startsWith(`${b}/`);
        if (within(target, source) || within(source, target)) {
          return Promise.resolve(err({ path: to, message: `overlaps ${from}, which it would replace` }));
        }
        const files = listFiles(source).filter(keep);
        rmSync(at(to), { recursive: true, force: true });
        mkdirSync(at(to), { recursive: true });
        for (const file of files) {
          cpSync(join(source, file), join(at(to), file));
        }
        return Promise.resolve(ok(files));
      } catch (e) {
        return Promise.resolve(err(ioError(from, e)));
      }
    },
    absolute: at,
  };
}

/** Matches like the file system's glob: any positive pattern, and none of the `!` exclusions. */
export const picomatchMatcher: GlobMatcher = {
  matches(path, patterns) {
    const include = patterns.filter((p) => !p.startsWith('!'));
    const exclude = patterns.filter((p) => p.startsWith('!')).map((p) => p.slice(1));
    return include.length > 0 && picomatch(include)(path) && (exclude.length === 0 || !picomatch(exclude)(path));
  },
};
