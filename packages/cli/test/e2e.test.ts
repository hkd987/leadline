// End to end: the CLI as users run it (the plugin's launcher, which runs src/bin.ts in a separate
// Node process), on a throwaway git project, through init, lint, plan, record and verify. Real
// file system, git, tree-sitter and child processes; Lean and code-proof's checker are stand-ins
// on disk, so the test needs Node, git, sh and python3 but no Lean.
import { spawnSync } from 'node:child_process';
import { chmodSync, cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { describe, expect, it } from 'vitest';
import { CODE_PROOF_COMMIT } from '../src/commands.ts';

const LAUNCHER = fileURLToPath(new URL('../../../plugin/bin/leadline', import.meta.url));

const FEES = `/** Monthly advisory fee in cents: 0.25% of the balance, rounded down, capped. */
export function calculateFee(balanceCents: number, capCents: number): number {
  if (balanceCents <= 0) {
    return 0;
  }
  const fee = Math.floor(balanceCents / 400);
  return fee > capCents ? capCents : fee;
}

/** Splits an amount into \`parts\` shares that differ by at most one cent and sum to the amount. */
export function splitEvenly(amountCents: number, parts: number): number[] {
  const share = Math.floor(amountCents / parts);
  return Array.from({ length: parts }, (_, i) => (i < amountCents - share * parts ? share + 1 : share));
}
`;

const FEATURE = `Feature: Advisory fees

  @proves:calculateFee @pattern:bounds
  Rule: The fee is never negative and never exceeds the cap
    Assumes: capCents is zero or greater

    Scenario: a large balance hits the cap
      Given a balance of 10000000 cents and a cap of 1000 cents
      Then the fee is 1000 cents

  @proves:splitEvenly @pattern:conservation
  Rule: The shares sum to the amount
    Assumes: parts is a positive safe integer

    Scenario: three ways
      Given 100 cents split 3 ways
      Then the shares are 34, 33 and 33
`;

/** code-proof's checker as it reports: PASS with the file's theorem, FAIL on a `sorry`. */
const CHECKER = `import re, sys
text = open(sys.argv[1]).read()
theorem = re.search(r"^theorem\\s+(\\w+_ok)\\b", text, re.M)
if theorem is None or "sorry" in text:
    print("breeze-check: FAIL audit: sorry")
    sys.exit(1)
print(f"breeze-check: PASS {theorem.group(1)} (wp proof)")
`;

interface Project {
  /** The temp folder holding the project, the stand-ins and HOME; removed when the test ends. */
  readonly base: string;
  readonly root: string;
  write(path: string, text: string): void;
  read(path: string): string;
  /** Runs `leadline <args>` in the project. */
  leadline(...args: string[]): { code: number | null; out: string; err: string };
  git(...args: string[]): string;
  /** The commit the stand-in code-proof checkout is at. */
  readonly codeProofCommit: string;
}

function project(): Project {
  const base = mkdtempSync(join(tmpdir(), 'leadline-e2e-'));
  const root = join(base, 'app');
  mkdirSync(root);
  const write = (path: string, text: string): void => {
    const file = join(root, path);
    mkdirSync(dirname(file), { recursive: true });
    writeFileSync(file, text);
  };
  // `lake` and the checker stand in for Lean and code-proof; HOME keeps the user's own config out.
  const bin = join(base, 'bin');
  mkdirSync(bin);
  writeFileSync(join(bin, 'lake'), '#!/bin/sh\necho "Lake version 5.0.0 (Lean version 4.35.0)"\n');
  chmodSync(join(bin, 'lake'), 0o755);
  const breeze = join(base, 'code-proof', 'skills', 'code-proof', 'breeze');
  mkdirSync(join(breeze, 'bin'), { recursive: true });
  mkdirSync(join(breeze, 'lean'));
  writeFileSync(join(breeze, 'bin', 'breeze_check.py'), CHECKER);
  writeFileSync(join(breeze, 'lean', 'lean-toolchain'), 'leanprover/lean4:v4.35.0\n');
  mkdirSync(join(base, 'home'));
  const env: NodeJS.ProcessEnv = {
    PATH: `${bin}:${process.env['PATH'] ?? ''}`,
    HOME: join(base, 'home'),
    LEADLINE_CODE_PROOF: join(base, 'code-proof'),
    GIT_CONFIG_NOSYSTEM: '1',
    GIT_AUTHOR_NAME: 'Test',
    GIT_AUTHOR_EMAIL: 'test@example.com',
    GIT_COMMITTER_NAME: 'Test',
    GIT_COMMITTER_EMAIL: 'test@example.com',
  };
  const run = (command: string, args: readonly string[], cwd = root): { code: number | null; out: string; err: string } => {
    const r = spawnSync(command, args, { cwd, env, encoding: 'utf8', timeout: 60_000 });
    return { code: r.status, out: r.stdout.trim(), err: r.stderr.trim() };
  };
  const git = (cwd: string, args: readonly string[]): string => {
    const r = run('git', args, cwd);
    if (r.code !== 0) {
      throw new Error(`git ${args.join(' ')}: ${r.err}`);
    }
    return r.out;
  };
  // The stand-in is a git checkout, as fetch-code-proof.sh leaves one, so Leadline can read its commit.
  const codeProof = join(base, 'code-proof');
  git(codeProof, ['init', '-q']);
  git(codeProof, ['add', '-A']);
  git(codeProof, ['commit', '-q', '-m', 'Stand-in code-proof']);
  return {
    base,
    root,
    write,
    read: (path) => readFileSync(join(root, path), 'utf8'),
    leadline: (...args) => run('sh', [LAUNCHER, ...args]),
    git: (...args) => git(root, args),
    codeProofCommit: git(codeProof, ['rev-parse', 'HEAD']),
  };
}

/** The model's answers on a few inputs, as a Breeze run's differential test holds them: balance, cap, fee. */
const CASES = ['0 1000 0', '-5 1000 0', '399 1000 0', '400000 1000 1000', '10000000 1000 1000', '800 0 0'].join('\n');

/** A stand-in for Breeze's differential test: the run's copy of the code against the model's answers. */
const DRIVER = `import { readFileSync } from 'node:fs';
const { calculateFee } = await import('../fees.ts');
let agreed = 0;
let disagreed = 0;
for (const line of readFileSync('cases.txt', 'utf8').trim().split('\\n')) {
  const [balance, cap, fee] = line.split(' ').map(Number);
  if (calculateFee(balance, cap) === fee) agreed += 1; else disagreed += 1;
}
console.log(\`difftest calculateFee: \${agreed} agreed, \${disagreed} disagreed\`);
process.exit(disagreed === 0 ? 0 : 1);
`;

/** A finished Breeze run, as code-proof leaves it, for `calculateFee` as `source` has it. */
function writeRun(p: Project, folder: string, source: string): void {
  p.write(`${folder}/INPUT.md`, [
    '# Input',
    '',
    '`calculateFee` in `src/domain/fees.ts`.',
    '',
    '```gherkin',
    'Rule: The fee is never negative and never exceeds the cap',
    '  Assumes: capCents is zero or greater',
    '```',
    '',
  ].join('\n'));
  p.write(`${folder}/fees.ts`, source);
  p.write(`${folder}/LEDGER.md`, `# Ledger\n\nfrozen: ${'a'.repeat(64)}\n`);
  p.write(`${folder}/Verify.lean`, 'theorem calculateFee_ok : True := trivial\n');
  p.write(`${folder}/REPORT.md`, '# calculateFee — breeze lane: no bug found in the encoding\n\nThe fee stays within 0 and the cap.\n');
  p.write(`${folder}/difftest/run.sh`, '#!/usr/bin/env bash\nexec node driver.mjs\n');
  p.write(`${folder}/difftest/driver.mjs`, DRIVER);
  p.write(`${folder}/difftest/cases.txt`, `${CASES}\n`);
}

describe('leadline end to end', () => {
  it('takes a project from init to a proved rule, then catches a change that breaks the rule', { timeout: 120_000 }, () => {
    const p = project();
    try {
      p.write('src/domain/fees.ts', FEES);
      p.write('features/fees.feature', FEATURE);
      p.git('init', '-q', '-b', 'main');

      // init writes the config; lint resolves both rules to their functions.
      const init = p.leadline('init');
      expect(init.code).toBe(0);
      expect(init.out).toContain('Wrote leadline.json for typescript and .leadline/README.md.');
      expect(p.leadline('lint')).toMatchObject({ code: 0, out: '2 rules on 2 functions: 0 errors, 0 warnings.' });
      p.git('add', '-A');
      p.git('commit', '-q', '-m', 'Add fees');

      // plan names the run folder for each rule without evidence.
      const plan = p.leadline('plan', '--json');
      expect(plan.code).toBe(0);
      const pending = (JSON.parse(plan.out) as { pending: { key: string; runName: string }[] }).pending;
      expect(pending.map((r) => r.key)).toEqual([
        'calculateFee#fee-never-negative-never-exceeds-cap',
        'splitEvenly#shares-sum-amount',
      ]);
      const run = `.code-proof/breeze/${pending[0]?.runName ?? ''}`;

      // record refuses a code-proof checkout at another commit than the pin, then copies the run into
      // the manifest with the current hashes once the pin names the checkout's commit.
      writeRun(p, run, FEES);
      const refused = p.leadline('record', run);
      expect(refused.code).toBe(2);
      expect(refused.err).toContain(`is at commit ${p.codeProofCommit.slice(0, 12)}, but leadline.json pins ${CODE_PROOF_COMMIT.slice(0, 12)}.`);
      p.write('leadline.json', p.read('leadline.json').replace(CODE_PROOF_COMMIT, p.codeProofCommit));
      const recorded = p.leadline('record', run);
      expect(recorded.code).toBe(0);
      expect(recorded.out).toContain('Recorded calculateFee#fee-never-negative-never-exceeds-cap: rule proved on model (Breeze)');
      const evidence = '.leadline/evidence/calculateFee/fee-never-negative-never-exceeds-cap';
      expect(JSON.parse(p.read(`${evidence}/entry.json`))).toMatchObject({
        result: 'proved',
        theorem: 'calculateFee_ok',
        codeProofCommit: p.codeProofCommit,
        leanToolchain: 'leanprover/lean4:v4.35.0',
      });

      // verify re-checks the proof through the checker and runs the differential test on the live
      // code; advisory mode only warns about the missing rule.
      let verify = p.leadline('verify');
      expect(verify).toMatchObject({ code: 0, err: '' });
      expect(verify.out).not.toContain('differential test');
      expect(verify.out).toContain('2 rules: 1 proved, 1 missing. Verdict: warn.');
      expect(verify.out).toContain('Re-checked 1 of 1 fresh entries.');

      // --changed-since asks git which evidence changed: none once the evidence is committed. The pass
      // above is remembered in HOME's cache, so the same proof is not run again unless --no-cache says so.
      p.git('add', '-A');
      p.git('commit', '-q', '-m', 'Prove calculateFee');
      expect(p.leadline('verify', '--changed-since', 'HEAD~1').out).toContain(
        'Re-checked 1 of 1 fresh entries (1 passed before on this machine with the same files, code-proof commit and Lean; --no-cache runs them again); the rest are unchanged since HEAD~1.',
      );
      expect(p.leadline('verify', '--no-cache').out).toContain('Re-checked 1 of 1 fresh entries.');
      expect(p.leadline('verify', '--changed-since', 'HEAD').out).toContain('Re-checked 0 of 1 fresh entries');

      // Evidence the checker rejects fails verify, whatever the mode: the changed file misses the cache.
      p.write(`${evidence}/Verify.lean`, 'theorem calculateFee_ok : True := sorry\n');
      verify = p.leadline('verify');
      expect(verify.code).toBe(1);
      expect(verify.out).toContain('audit: sorry');
      p.git('checkout', '-q', '--', evidence);

      // The review's case: a change that breaks the rule. The proof goes stale, which enforced mode fails.
      p.write('leadline.json', p.read('leadline.json').replace('"advisory"', '"enforced"'));
      const broken = FEES.replace('return fee > capCents ? capCents : fee;', 'return fee;');
      p.write('src/domain/fees.ts', broken);
      verify = p.leadline('verify', '--no-recheck');
      expect(verify.code).toBe(1);
      expect(verify.out).toContain('2 rules: 1 stale, 1 missing. Verdict: fail.');

      // Recording the old evidence again is refused, in place or as a copy: it encoded other code.
      const inPlace = p.leadline('record', evidence);
      expect(inPlace.code).toBe(2);
      expect(inPlace.err).toContain('is recorded evidence, not a Breeze run.');
      const old = '.code-proof/breeze/old-evidence';
      cpSync(join(p.root, evidence), join(p.root, old), { recursive: true });
      const copied = p.leadline('record', old, '--rule', 'calculateFee#fee-never-negative-never-exceeds-cap');
      expect(copied.code).toBe(1);
      expect(copied.err).toContain('Not recorded: the run is not about calculateFee#fee-never-negative-never-exceeds-cap as it is now:');
      expect(copied.err).toContain('its copy of fees.ts differs from src/domain/fees.ts');
      verify = p.leadline('verify', '--no-recheck');
      expect(verify.code).toBe(1);
      expect(verify.out).toContain('1 stale');

      // Swapping the live code into the old run gets it recorded, but verify runs the differential test
      // on the live code, which no longer gives the model's answers.
      p.write(`${old}/fees.ts`, broken);
      expect(p.leadline('record', old, '--rule', 'calculateFee#fee-never-negative-never-exceeds-cap').code).toBe(0);
      verify = p.leadline('verify');
      expect(verify.code).toBe(1);
      expect(verify.out).toContain('the differential test disagrees with the live code: difftest calculateFee: 4 agreed, 2 disagreed');
      expect(verify.out).toContain('Verdict: fail.');
      expect(p.leadline('status').code).toBe(0);
    } finally {
      rmSync(p.base, { recursive: true, force: true });
    }
  });
});
