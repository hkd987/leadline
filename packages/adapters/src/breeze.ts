// The one module that knows code-proof's Breeze formats: the run folder, REPORT.md headlines,
// Verify.lean theorems, LEDGER.md freeze hashes, and the output of breeze_check.py and
// breeze_replay.py. An upstream format change should touch this file only (spec: Security and operations).
import { createHash } from 'node:crypto';
import { copyFileSync, cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, statSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, dirname, join } from 'node:path';
import type { Result } from '@leadline/core';
import { err, ok } from '@leadline/core';
import type { BreezeReader, BreezeRun, CheckCache, CheckOutcome, DifftestOutcome, DifftestRunner, ProofChecker, ReplayOutcome } from '@leadline/ports';
import { listFiles } from './fs.ts';
import type { RunResult, Runner } from './process.ts';
import { runProcess } from './process.ts';

/**
 * The Breeze folder (holding `bin/` and `lean/`) inside a code-proof repository checkout or an
 * installed skill folder such as `~/.claude/skills/code-proof`, or undefined if neither.
 */
export function findBreeze(dir: string): string | undefined {
  return [join(dir, 'skills', 'code-proof', 'breeze'), join(dir, 'breeze')].find((d) => existsSync(join(d, 'bin', 'breeze_check.py')));
}

const HEADLINE = /^#\s+(.+?)\s+[—–-]\s+breeze lane:\s+(.+?)\s*$/u;
const THEOREM = /^theorem\s+(\w+_(?:not_)?ok)\b/gmu;
const FROZEN = /^frozen:\s*`?([0-9a-f]{64})`?/gmu;
const VERIFY = /^Verify(?:_(wp|sc))?\.lean$/u;

/** Text files of a run worth keeping as evidence; build output and caches are dropped. */
const EVIDENCE_EXTENSIONS = new Set(['md', 'lean', 'py', 'c', 'h', 'rs', 'ts', 'mts', 'js', 'mjs', 'java', 'txt', 'sh', 'toml', 'json', 'log']);
const SKIPPED_DIRS = /(^|\/)(\.lake|build|target|out|__pycache__|node_modules)\//u;
const MAX_EVIDENCE_BYTES = 1024 * 1024;

export function isEvidenceFile(path: string, bytes: number): boolean {
  const ext = path.includes('.') ? path.slice(path.lastIndexOf('.') + 1) : '';
  return EVIDENCE_EXTENSIONS.has(ext) && !SKIPPED_DIRS.test(path) && bytes <= MAX_EVIDENCE_BYTES;
}

function lastMatch(text: string, pattern: RegExp): string | undefined {
  return [...text.matchAll(pattern)].at(-1)?.[1];
}

/** The witness call: the template's `- Call:` line, else the first paragraph of `## Witness`. */
export function readWitness(report: string): string | undefined {
  const section = /^## Witness\s*$([\s\S]*?)(?=^## |(?![\s\S]))/mu.exec(report)?.[1];
  if (section === undefined) {
    return undefined;
  }
  const call = /^-\s*Call:\s*(.+)$/mu.exec(section)?.[1];
  const text = call ?? section.trim().split(/\n\s*\n/u, 1).join('');
  const witness = text.replace(/\s+/gu, ' ').replace(/\.$/u, '').trim();
  return witness.length === 0 ? undefined : witness.slice(0, 500);
}

/**
 * Maps a Breeze outcome to a Leadline result. Only "no bug found in the encoding" with `_ok`
 * theorems is a proof, and only "bug confirmed" with a `_not_ok` theorem is a refutation;
 * every other outcome (bug suspected, spurious counterexample, inconclusive, no counterexample
 * found) records nothing established.
 */
export function resultOf(outcome: string, theorems: readonly string[]): Result<BreezeRun['result'], string> {
  const refutations = theorems.filter((t) => t.endsWith('_not_ok'));
  if (outcome.startsWith('no bug found in the encoding')) {
    return theorems.length > 0 && refutations.length === 0
      ? ok('proved')
      : err(`the outcome is "${outcome}" but the run has ${theorems.length === 0 ? 'no checked theorem' : 'a refutation theorem'}`);
  }
  if (outcome === 'bug confirmed') {
    return refutations.length > 0 ? ok('refuted') : err('the outcome is "bug confirmed" but the run has no `_not_ok` theorem');
  }
  return ok('inconclusive');
}

/** Reads a Breeze run folder (`.code-proof/breeze/<name>/`). */
export const breezeReader: BreezeReader = {
  read(dir): Promise<Result<BreezeRun, readonly string[]>> {
    if (!existsSync(dir) || !statSync(dir).isDirectory()) {
      return Promise.resolve(err([`${dir} is not a Breeze run folder`]));
    }
    const files = listFiles(dir);
    const problems: string[] = [];
    const read = (file: string): string => readFileSync(join(dir, file), 'utf8');
    if (!files.includes('INPUT.md')) {
      problems.push('INPUT.md is missing; Breeze records the function and its source revision there');
    }
    if (!files.includes('REPORT.md')) {
      problems.push('REPORT.md is missing; the run has no result yet');
      return Promise.resolve(err(problems));
    }
    const report = read('REPORT.md');
    const headline = report.split('\n').find((l) => l.trim().length > 0) ?? '';
    const match = HEADLINE.exec(headline);
    if (match === null) {
      problems.push(`REPORT.md must open with "# <function> — breeze lane: <outcome>"; found "${headline}"`);
      return Promise.resolve(err(problems));
    }
    const [, entryFunction = '', outcome = ''] = match;
    const verifyFiles = files.filter((f) => VERIFY.test(f));
    const theorems: string[] = [];
    let frozenHash: string | undefined;
    for (const file of verifyFiles) {
      const found = [...read(file).matchAll(THEOREM)].map((m) => m[0].replace(/^theorem\s+/u, ''));
      if (found.length !== 1) {
        problems.push(`${file} must hold exactly one theorem named <x>_ok or <x>_not_ok; found ${found.length}`);
      }
      theorems.push(...found);
      const ledger = ledgerOf(file);
      const frozen = files.includes(ledger) ? lastMatch(read(ledger), FROZEN) : undefined;
      if (frozen === undefined) {
        problems.push(`${ledger} has no "frozen: <sha256>" line; Breeze freezes the spec before the proof`);
      }
      frozenHash ??= frozen;
    }
    const result = resultOf(outcome, theorems);
    if (!result.ok) {
      problems.push(result.error);
    }
    if (problems.length > 0 || !result.ok) {
      return Promise.resolve(err(problems));
    }
    const witness = result.value === 'refuted' ? readWitness(report) : undefined;
    const [theorem] = theorems;
    return Promise.resolve(
      ok({
        dir,
        name: basename(dir),
        entryFunction,
        outcome,
        result: result.value,
        ...(theorem === undefined ? {} : { theorem }),
        semantics: verifyFiles.map((f) => VERIFY.exec(f)?.[1] ?? 'wp'),
        ...(frozenHash === undefined ? {} : { frozenHash }),
        evidenceFiles: files.filter((f) => isEvidenceFile(f, statSync(join(dir, f)).size)),
        ...(witness === undefined ? {} : { witness }),
        input: read('INPUT.md'),
      }),
    );
  },
};

/** The Lean toolchain Breeze's package pins, such as `leanprover/lean4:v4.35.0`. */
export function breezeToolchain(breezeDir: string): string | undefined {
  const file = join(breezeDir, 'lean', 'lean-toolchain');
  return existsSync(file) ? readFileSync(file, 'utf8').trim() : undefined;
}

const PASS = /^breeze-check: PASS (\S+) \((?:\w+ )?(proof|refutation)\)/u;
const FAIL = /^breeze-check: FAIL (.+)$/u;

/** Interprets breeze_check.py's first output line. */
export function checkOutcome(stdout: string): CheckOutcome {
  const first = stdout.split('\n', 1).join('');
  const pass = PASS.exec(first);
  if (pass !== null) {
    const [, theorem = '', verdict] = pass;
    return { kind: 'passed', theorem, verdict: verdict === 'refutation' ? 'refutation' : 'proof' };
  }
  const fail = FAIL.exec(first);
  return { kind: 'failed', reason: fail?.[1] ?? `unexpected checker output: ${first.slice(0, 200)}` };
}

/** The first line of what a failed `lake --version` said. */
const leanProblem = (r: RunResult): string =>
  r.kind === 'failed' ? r.reason : (r.stderr.trim() || r.stdout.trim() || `exit code ${r.code}`).split('\n', 1).join('');

/** The ledger breeze_check.py reads the freeze hash from: LEDGER.md beside Verify.lean, LEDGER_<sem>.md beside Verify_<sem>.lean. */
export function ledgerOf(verifyFile: string): string {
  const semantics = VERIFY.exec(basename(verifyFile))?.[1];
  return join(dirname(verifyFile), semantics === undefined ? 'LEDGER.md' : `LEDGER_${semantics}.md`);
}

/** The key a pass is remembered by: every input of breeze_check.py's verdict outside its trusted package. */
export function recheckKey(verifyFile: string, codeProofCommit: string, toolchain: string): string {
  const text = (file: string): string | null => (existsSync(file) ? readFileSync(file, 'utf8') : null);
  const inputs = ['leadline-recheck/1', codeProofCommit, toolchain, text(verifyFile), text(ledgerOf(verifyFile))];
  return createHash('sha256').update(JSON.stringify(inputs), 'utf8').digest('hex');
}

/** A remembered pass, or undefined for a miss or an entry that cannot be read. */
function recall(file: string): Record<string, unknown> | undefined {
  try {
    return JSON.parse(readFileSync(file, 'utf8')) as Record<string, unknown>;
  } catch {
    return undefined;
  }
}

function remembered(file: string): CheckOutcome | undefined {
  const { theorem, verdict } = recall(file) ?? {};
  return typeof theorem === 'string' && (verdict === 'proof' || verdict === 'refutation') ? { kind: 'passed', theorem, verdict, cached: true } : undefined;
}

/** Remembers a pass; the cache only saves time, so a failure to write it is ignored. */
function remember(file: string, value: Readonly<Record<string, unknown>>): void {
  try {
    mkdirSync(dirname(file), { recursive: true });
    writeFileSync(`${file}.${process.pid}.tmp`, `${JSON.stringify(value)}\n`);
    renameSync(`${file}.${process.pid}.tmp`, file);
  } catch {
    // An unwritable cache is a cache miss next time.
  }
}

/**
 * Re-checks evidence with code-proof's own checker: Lean compiles the file, then a trusted audit
 * rejects `sorry`, extra axioms, and changes to the frozen specification. With a cache, a pass is
 * remembered, and the same files at the same code-proof commit and Lean toolchain are not run again.
 */
export function breezeChecker(breezeDir: string, run: Runner = runProcess, cache?: CheckCache): ProofChecker {
  const script = join(breezeDir, 'bin', 'breeze_check.py');
  const toolchain = breezeToolchain(breezeDir) ?? 'unknown';
  let lean: Promise<string | undefined> | undefined;
  const uncached = async (verifyFile: string): Promise<CheckOutcome> => {
    if (!existsSync(script)) {
      return { kind: 'unavailable', reason: `no Breeze checker at ${script}` };
    }
    // Probe where Breeze's package pins its toolchain: elan picks the Lean version from the
    // `lean-toolchain` file there, and a machine may have no default toolchain at all.
    lean ??= run('lake', ['--version'], { cwd: join(breezeDir, 'lean'), timeoutMs: 60_000 }).then((r) =>
      r.kind === 'exited' && r.code === 0 ? undefined : `Lean (lake) is not ready: ${leanProblem(r)}; install it with elan`,
    );
    const missing = await lean;
    if (missing !== undefined) {
      return { kind: 'unavailable', reason: missing };
    }
    const result = await run('python3', [script, verifyFile], { cwd: breezeDir, timeoutMs: 20 * 60_000 });
    if (result.kind === 'failed') {
      return { kind: 'unavailable', reason: `breeze_check.py could not run: ${result.reason}` };
    }
    return result.code === 2 ? { kind: 'failed', reason: result.stdout.trim() || result.stderr.trim() } : checkOutcome(result.stdout);
  };
  const checked = async (verifyFile: string): Promise<CheckOutcome> => {
    const file = cache === undefined ? undefined : join(cache.dir, `${recheckKey(verifyFile, cache.codeProofCommit, toolchain)}.json`);
    const hit = file === undefined ? undefined : remembered(file);
    if (hit !== undefined) {
      return hit;
    }
    const outcome = await uncached(verifyFile);
    if (file !== undefined && outcome.kind === 'passed') {
      remember(file, { theorem: outcome.theorem, verdict: outcome.verdict });
    }
    return outcome;
  };
  return { check: checked };
}

/** Replay files Breeze's own replay tool runs: Python, C and Rust. */
export const BREEZE_REPLAY = /^replay(_(wp|sc))?\.(py|c|rs)$/u;

/** Runs breeze_replay.py on a folder and maps its exit code (0 reproduced, 1 not, 3 not run, 4 error). */
export async function breezeReplay(
  breezeDir: string,
  dir: string,
  run: Runner = runProcess,
  env: Readonly<Record<string, string>> = {},
): Promise<ReplayOutcome> {
  const script = join(breezeDir, 'bin', 'breeze_replay.py');
  if (!existsSync(script)) {
    return { kind: 'not-run', reason: `no Breeze replay tool at ${script}` };
  }
  const result = await run('python3', [script, dir], { cwd: dir, timeoutMs: 10 * 60_000, env });
  if (result.kind === 'failed') {
    return { kind: 'error', reason: `breeze_replay.py could not run: ${result.reason}` };
  }
  const [summary = ''] = result.stdout.trim().split('\n').slice(-1);
  switch (result.code) {
    case 0:
      return { kind: 'reproduced' };
    case 1:
      return { kind: 'not-reproduced' };
    case 3:
      return { kind: 'not-run', reason: summary };
    default:
      return { kind: 'error', reason: summary || result.stderr.trim() };
  }
}

const DIFFTEST = join('difftest', 'run.sh');

/**
 * What a differential test said: its tally (`difftest <name>: ...`, on stdout by convention, while
 * each disagreeing input goes to stderr), else the last line it printed.
 */
function lastLine(r: RunResult): string {
  const lines = `${r.stdout}\n${r.stderr}`.split('\n').map((l) => l.trim()).filter((l) => l.length > 0);
  return lines.findLast((l) => l.startsWith('difftest ')) ?? lines.at(-1) ?? 'no output';
}

/** Maps run.sh's exit code: 0 all agreed, 1 some disagreed, 2 some failed to run, 3 not checkable here. */
export function difftestOutcome(r: RunResult): DifftestOutcome {
  if (r.kind === 'failed') {
    return { kind: 'failed', reason: `difftest/run.sh did not finish: ${r.reason}` };
  }
  switch (r.code) {
    case 0:
      return { kind: 'agreed' };
    case 1:
      return { kind: 'disagreed', detail: lastLine(r) };
    case 3:
      return { kind: 'not-checkable', reason: lastLine(r) };
    default:
      return { kind: 'failed', reason: `difftest/run.sh exited ${r.code}: ${lastLine(r)}` };
  }
}

/** The key an agreement is remembered by: the test and copies as run, the live files, the code-proof commit and the toolchain. */
function difftestKey(copy: string, liveFiles: readonly string[], codeProofCommit: string, toolchain: string): string {
  const files = listFiles(copy).map((f) => [f, readFileSync(join(copy, f), 'utf8')]);
  const live = liveFiles.map((f) => [f, existsSync(f) ? readFileSync(f, 'utf8') : null]);
  return createHash('sha256').update(JSON.stringify(['leadline-difftest/1', codeProofCommit, toolchain, files, live]), 'utf8').digest('hex');
}

/**
 * Re-runs an evidence folder's differential test, `difftest/run.sh`, against the live code. It runs
 * in a scratch copy laid out like Breeze's own examples (the run in `examples/<name>/`, beside links
 * to the Breeze folder's `lean/` and `bin/`), with each live file in place of the run's copy of the
 * same name, and with `BREEZE` and `LEADLINE_REPO` set. With a cache, an agreement is remembered.
 */
export function breezeDifftest(breezeDir: string, run: Runner = runProcess, cache?: CheckCache): DifftestRunner {
  const toolchain = breezeToolchain(breezeDir) ?? 'unknown';
  return {
    async run(evidenceDir, projectRoot, liveFiles) {
      if (!existsSync(join(evidenceDir, DIFFTEST))) {
        return { kind: 'none' };
      }
      const scratch = mkdtempSync(join(tmpdir(), 'leadline-difftest-'));
      try {
        const copy = join(scratch, 'examples', basename(evidenceDir));
        cpSync(evidenceDir, copy, { recursive: true });
        for (const live of liveFiles.filter((f) => existsSync(join(copy, basename(f))))) {
          copyFileSync(live, join(copy, basename(live)));
        }
        symlinkSync(join(breezeDir, 'lean'), join(scratch, 'lean'));
        symlinkSync(join(breezeDir, 'bin'), join(scratch, 'bin'));
        const file = cache === undefined ? undefined : join(cache.dir, `difftest-${difftestKey(copy, liveFiles, cache.codeProofCommit, toolchain)}.json`);
        if (file !== undefined && recall(file)?.['agreed'] === true) {
          return { kind: 'agreed', cached: true };
        }
        const env = { BREEZE: breezeDir, LEADLINE_REPO: projectRoot };
        const outcome = difftestOutcome(await run('bash', [join(copy, DIFFTEST)], { cwd: join(copy, 'difftest'), timeoutMs: 20 * 60_000, env }));
        if (file !== undefined && outcome.kind === 'agreed') {
          remember(file, { agreed: true });
        }
        return outcome;
      } finally {
        rmSync(scratch, { recursive: true, force: true });
      }
    },
  };
}
