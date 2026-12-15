// Replays counterexamples in the language's own runtime. Breeze's replay tool runs Python, C and
// Rust; Leadline adds TypeScript (Node) and Java with the same convention: the replay exits 42 when
// the bug shows and 0 when the run behaves as the rule says.
import { cpSync, mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import type { ReplayOutcome, ReplayRunner } from '@leadline/ports';
import { BREEZE_REPLAY, breezeReplay } from './breeze.ts';
import { listFiles } from './fs.ts';
import type { RunResult, Runner } from './process.ts';
import { runProcess } from './process.ts';

const BUG = 42;
const TIMEOUT_MS = 120_000;
const TS_REPLAY = /^replay(_(wp|sc))?\.(ts|mts|js|mjs)$/u;
const JAVA_REPLAY = /^Replay\.java$/u;

/** Breeze's precedence when several replays ran: reproduced, then error, then not run, then not reproduced. */
const PRECEDENCE: readonly ReplayOutcome['kind'][] = ['reproduced', 'error', 'not-run', 'not-reproduced'];

export function combine(outcomes: readonly ReplayOutcome[]): ReplayOutcome {
  for (const kind of PRECEDENCE) {
    const found = outcomes.find((o) => o.kind === kind);
    if (found !== undefined) {
      return found;
    }
  }
  return { kind: 'not-run', reason: 'no replay script in the evidence' };
}

function exitOutcome(what: string, result: RunResult): ReplayOutcome {
  if (result.kind === 'failed') {
    return { kind: 'error', reason: `${what}: ${result.reason}` };
  }
  if (result.code === BUG) {
    return { kind: 'reproduced' };
  }
  if (result.code === 0) {
    return { kind: 'not-reproduced' };
  }
  const tail = result.stderr.trim().split('\n').slice(-3).join(' ');
  return { kind: 'error', reason: `${what} exited ${result.code}, not 42 or 0: ${tail}` };
}

type Env = Readonly<Record<string, string>>;

async function javaReplay(dir: string, files: readonly string[], run: Runner, env: Env): Promise<ReplayOutcome> {
  const classes = join(dir, '.classes');
  const sources = files.filter((f) => f.endsWith('.java'));
  const compiled = await run('javac', ['-d', classes, ...sources], { cwd: dir, timeoutMs: TIMEOUT_MS, env });
  if (compiled.kind === 'failed' || compiled.code !== 0) {
    return { kind: 'error', reason: `javac failed: ${compiled.kind === 'failed' ? compiled.reason : compiled.stderr.trim()}` };
  }
  return exitOutcome('Replay.java', await run('java', ['-cp', classes, 'Replay'], { cwd: dir, timeoutMs: TIMEOUT_MS, env }));
}

/** Runs every replay in an evidence folder, in a scratch copy so the repository stays untouched. */
export function replayRunner(breezeDir: string, run: Runner = runProcess): ReplayRunner {
  return {
    async replay(evidenceDir, projectRoot) {
      const env: Env = { LEADLINE_REPO: projectRoot };
      const files = listFiles(evidenceDir).filter((f) => !f.includes('/'));
      const breeze = files.some((f) => BREEZE_REPLAY.test(f));
      const node = files.filter((f) => TS_REPLAY.test(f));
      const java = files.some((f) => JAVA_REPLAY.test(f));
      if (!breeze && node.length === 0 && !java) {
        return combine([]);
      }
      const scratch = mkdtempSync(join(tmpdir(), 'leadline-replay-'));
      try {
        cpSync(evidenceDir, scratch, { recursive: true });
        const outcomes: ReplayOutcome[] = [];
        if (breeze) {
          outcomes.push(await breezeReplay(breezeDir, scratch, run, env));
        }
        for (const file of node) {
          outcomes.push(exitOutcome(file, await run('node', [file], { cwd: scratch, timeoutMs: TIMEOUT_MS, env })));
        }
        if (java) {
          outcomes.push(await javaReplay(scratch, files, run, env));
        }
        return combine(outcomes);
      } finally {
        rmSync(scratch, { recursive: true, force: true });
      }
    },
  };
}
