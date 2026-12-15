import type { Result } from '@leadline/core';
import { err, ok } from '@leadline/core';
import type { Git } from '@leadline/ports';
import type { Runner } from './process.ts';
import { runProcess } from './process.ts';

/** Git through the `git` command, with paths relative to `root`. */
export function nodeGit(root: string, run: Runner = runProcess): Git {
  const git = async (args: readonly string[]): Promise<Result<readonly string[], string>> => {
    const result = await run('git', args, { cwd: root, timeoutMs: 60_000 });
    if (result.kind === 'failed') {
      return err(`git ${args.join(' ')}: ${result.reason}`);
    }
    if (result.code !== 0) {
      return err(`git ${args.join(' ')}: ${result.stderr.trim()}`);
    }
    return ok(result.stdout.split('\n').filter((l) => l.length > 0));
  };
  return {
    async changedFiles(ref) {
      if (ref.startsWith('-')) {
        return err(`"${ref}" is not a git ref`);
      }
      const changed = await git(['diff', '--name-only', '--relative', ref, '--']);
      if (!changed.ok) {
        return changed;
      }
      const untracked = await git(['ls-files', '--others', '--exclude-standard']);
      if (!untracked.ok) {
        return untracked;
      }
      return ok([...new Set([...changed.value, ...untracked.value])].sort());
    },
    async head() {
      // `--show-prefix` prints the root's path inside its checkout, an empty line (dropped) at the top.
      // A folder inside another checkout, such as a copy vendored into the project, is not its own.
      const lines = await git(['rev-parse', '--show-prefix', 'HEAD']);
      return lines.ok && lines.value.length === 1 ? lines.value[0] : undefined;
    },
  };
}
