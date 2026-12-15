// A temp project on disk, the real adapters, and fakes for Lean, replays, git and the clock.
import { appendFileSync, cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { onTestFinished } from 'vitest';
import type { Result } from '@leadline/core';
import { ok } from '@leadline/core';
import type { CheckCache, CheckOutcome, DifftestOutcome, ReplayOutcome } from '@leadline/ports';
import { CODE_PROOF_COMMIT } from '../src/commands.ts';
import type { Deps } from '../src/deps.ts';
import { main } from '../src/main.ts';
import { systemDeps } from '../src/wiring.ts';

export const BREEZE_FIXTURES = fileURLToPath(new URL('../../adapters/test/fixtures/breeze/', import.meta.url));
export const NOW = '2026-12-15T10:00:00.000Z';

export interface Fakes {
  /** Overrides the checker; by default every file passes with the theorem it holds. */
  check?: (file: string) => CheckOutcome;
  replay?: ReplayOutcome;
  changed?: Result<readonly string[], string>;
  /** The commit each code-proof copy is at; by default the pinned one. */
  head?: (dir: string) => string | undefined;
  checked: string[];
  replayed: string[];
  /** Overrides the differential test; by default it agrees. */
  difftest?: DifftestOutcome;
  /** Each differential test run: the evidence folder and the live files, relative to the project. */
  difftested: { dir: string; live: string[] }[];
  /** The cache each checker was made with. */
  caches: (CheckCache | undefined)[];
  /** The most checks that ran at once. */
  maxRunning: number;
}

export interface Harness {
  readonly root: string;
  readonly fakes: Fakes;
  /** The dependencies `run` uses; replace fields to fake more. */
  deps: Deps;
  write(path: string, text: string): void;
  read(path: string): string;
  /**
   * Copies a recorded code-proof run into `.code-proof/breeze/<name>`, as a run of the current code
   * would be: its copies of the source are the live files in `src/app/domain/`, and its INPUT.md
   * quotes the feature files' rules.
   */
  copyRun(fixture: string, name: string): string;
  run(...argv: string[]): Promise<{ code: number; out: string; err: string }>;
  /** A code-proof checkout with a Breeze checker, as `findBreeze` expects. */
  codeProof(dir?: string): string;
}

function theoremIn(file: string): CheckOutcome {
  const theorem = /^theorem\s+(\w+_(?:not_)?ok)\b/mu.exec(readFileSync(file, 'utf8'))?.[1] ?? 'none';
  return { kind: 'passed', theorem, verdict: theorem.endsWith('_not_ok') ? 'refutation' : 'proof' };
}

export function harness(env: Readonly<Record<string, string | undefined>> = {}): Harness {
  const root = mkdtempSync(join(tmpdir(), 'leadline-cli-'));
  onTestFinished(() => {
    rmSync(root, { recursive: true, force: true });
  });
  const fakes: Fakes = { checked: [], replayed: [], difftested: [], caches: [], maxRunning: 0 };
  let running = 0;
  const out: string[] = [];
  const errs: string[] = [];
  const real = systemDeps(root, { HOME: join(root, 'home'), ...env }, { out: (t) => out.push(t), err: (t) => errs.push(t) });
  const deps: Deps = {
    ...real,
    clock: { now: () => NOW },
    cpus: 2,
    git: (dir) => ({
      changedFiles: () => Promise.resolve(fakes.changed ?? ok([])),
      head: () => Promise.resolve(fakes.head === undefined ? CODE_PROOF_COMMIT : fakes.head(dir)),
    }),
    checker: (_dir, cache) => {
      fakes.caches.push(cache);
      return {
        async check(file) {
          fakes.checked.push(file.slice(root.length + 1));
          running += 1;
          fakes.maxRunning = Math.max(fakes.maxRunning, running);
          await new Promise((resolve) => setTimeout(resolve, 1));
          running -= 1;
          return (fakes.check ?? theoremIn)(file);
        },
      };
    },
    difftester: () => ({
      run(dir, _root, live) {
        fakes.difftested.push({ dir: dir.slice(root.length + 1), live: live.map((f) => f.slice(root.length + 1)) });
        return Promise.resolve(fakes.difftest ?? { kind: 'agreed' });
      },
    }),
    replayer: () => ({
      replay(dir) {
        fakes.replayed.push(dir.slice(root.length + 1));
        return Promise.resolve(fakes.replay ?? { kind: 'reproduced' });
      },
    }),
  };
  const write = (path: string, text: string): void => {
    mkdirSync(dirname(join(root, path)), { recursive: true });
    writeFileSync(join(root, path), text);
  };
  const h: Harness = {
    root,
    fakes,
    deps,
    write,
    read: (path) => readFileSync(join(root, path), 'utf8'),
    copyRun(fixture, name) {
      const to = `.code-proof/breeze/${name}`;
      cpSync(join(BREEZE_FIXTURES, fixture), join(root, to), { recursive: true });
      for (const file of readdirSync(join(root, to))) {
        const live = join(root, 'src/app/domain', file);
        if (existsSync(live)) {
          cpSync(live, join(root, to, file));
        }
      }
      const features = join(root, 'features/helpers.feature');
      if (existsSync(features)) {
        appendFileSync(join(root, to, 'INPUT.md'), `\n## The rule\n\n\`\`\`gherkin\n${readFileSync(features, 'utf8')}\`\`\`\n`);
      }
      return to;
    },
    async run(...argv) {
      out.length = 0;
      errs.length = 0;
      const code = await main(argv, h.deps);
      return { code, out: out.join('\n'), err: errs.join('\n') };
    },
    codeProof(dir = 'code-proof') {
      write(`${dir}/skills/code-proof/breeze/bin/breeze_check.py`, '# fake\n');
      write(`${dir}/skills/code-proof/breeze/lean/lean-toolchain`, 'leanprover/lean4:v4.35.0\n');
      return join(root, dir);
    },
  };
  return h;
}

/** A Python project with two rules: max3 (proved in the fixtures) and slot (refuted). */
export const MAX3 = `def max3(a, b, c):
    return max2(max2(a, b), c)


def max2(a, b):
    return a if a >= b else b
`;

export const SLOT = `TABLE = ["a", "b", "c", "d", "e", "f", "g", "h"]


def slot(name):
    return TABLE[ord(name[0]) % 10]
`;

export const FEATURE = `Feature: Helpers

  @proves:max3 @pattern:bounds
  Rule: max3 returns the largest input
    Assumes: integers only

    Scenario: three numbers
      Given the numbers 1, 3 and 2
      Then max3 is 3

  @proves:slot @pattern:total
  Rule: slot is defined for every name
    Assumes: any string

    Scenario: a name
      Given the name "x"
      Then slot returns a table entry
`;

export async function pythonProject(env: Readonly<Record<string, string | undefined>> = {}): Promise<Harness> {
  const h = harness(env);
  const init = await h.run('init', '--languages', 'python');
  if (init.code !== 0) {
    throw new Error(init.err);
  }
  h.write('src/app/domain/max3.py', MAX3);
  h.write('src/app/domain/slot.py', SLOT);
  h.write('features/helpers.feature', FEATURE);
  h.codeProof('.leadline/code-proof');
  return h;
}
