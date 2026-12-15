import {
  breezeChecker, breezeDifftest, breezeReader, breezeToolchain, cpuCount, createSourceIndexer, cucumberGherkin, findBreeze, nodeFileSystem, nodeGit, nodeHasher,
  picomatchMatcher, replayRunner, runProcess, systemClock,
} from '@leadline/adapters';
import type { Output } from '@leadline/ports';
import type { Deps } from './deps.ts';

/** The real adapters, for the installed CLI. */
export function systemDeps(cwd: string, env: Readonly<Record<string, string | undefined>>, output: Output): Deps {
  return {
    output,
    cwd,
    env,
    fileSystem: nodeFileSystem,
    matcher: picomatchMatcher,
    parser: cucumberGherkin,
    indexer: () => createSourceIndexer(nodeHasher),
    hasher: nodeHasher,
    clock: systemClock,
    git: (root) => nodeGit(root),
    breeze: breezeReader,
    findBreeze,
    toolchain: breezeToolchain,
    checker: (dir, cache) => breezeChecker(dir, runProcess, cache),
    difftester: (dir, cache) => breezeDifftest(dir, runProcess, cache),
    cpus: cpuCount(),
    replayer: (dir) => replayRunner(dir),
  };
}
