import type { Counterexample, Entry, Rule } from '@leadline/core';
import { ENTRY_FILE, ENTRY_SCHEMA_VERSION, EVIDENCE_DIR, encodeEntry, evidencePath, parseRunName, ruleKey, symbolDir, unquotedRuleLines } from '@leadline/core';
import type { BreezeRun } from '@leadline/ports';
import type { Invocation } from '../args.ts';
import type { ExitCode } from '../commands.ts';
import { EXIT } from '../commands.ts';
import type { Deps } from '../deps.ts';
import type { Analysis, Project, Resolved } from '../project.ts';
import { PIN_FIX, locateCodeProof, open, pinMismatch } from '../project.ts';
import { STATE_TEXT, formatProblem, json, plural } from '../report.ts';

/** The rule a run is for: `--rule symbol#rule-id`, else the run folder's name as `plan` gave it. */
function findRule(analysis: Analysis, run: BreezeRun, flag: string | undefined): Rule | string {
  if (flag !== undefined) {
    return analysis.rules.find((r) => ruleKey(r) === flag) ?? `No rule ${flag}. Run "leadline plan" to list the rules and their keys.`;
  }
  const parsed = parseRunName(run.name);
  const rule = analysis.rules.find((r) => symbolDir(r.symbol) === parsed?.symbolDir && r.ruleId === parsed.ruleId);
  return rule ?? `The run folder ${run.name} does not name a rule. Name it as "leadline plan" says, or pass --rule <symbol#rule-id>.`;
}

/** The bare function name of a REPORT.md headline, such as `calculateFee` for `` `Fees.calculateFee(long)` ``. */
const bareName = (name: string): string =>
  name
    .replace(/`/gu, '')
    .replace(/\(.*$/u, '')
    .split(/[.:#]/u)
    .slice(-1)
    .join('');

interface Options {
  readonly duration: number | undefined;
  readonly regressionTest: string | undefined;
}

async function readOptions(inv: Invocation, project: Project): Promise<Options | string> {
  const durationFlag = inv.flags.get('duration');
  if (durationFlag !== undefined && !/^\d+(\.\d+)?$/u.test(durationFlag)) {
    return `--duration takes a number of seconds; got "${durationFlag}".`;
  }
  const duration = durationFlag === undefined ? undefined : Number(durationFlag);
  const regressionTest = inv.flags.get('regression-test');
  if (regressionTest !== undefined && !(await project.fs.exists(regressionTest))) {
    return `--regression-test ${regressionTest} does not exist; give its path relative to ${project.root}.`;
  }
  return { duration, regressionTest };
}

const fileName = (path: string): string => path.slice(path.lastIndexOf('/') + 1);

/**
 * Why the run is not about the rule and its function as they are now: Breeze copies the source it
 * encodes into the run folder, and the run quotes the rule in INPUT.md. A copy that differs from every
 * live file of its name, or a rule line INPUT.md does not quote, means the proof is about other code
 * or other wording, and recording it would stamp it with the current hashes.
 */
async function provenance(deps: Deps, project: Project, run: BreezeRun, resolved: Resolved): Promise<readonly string[]> {
  const problems: string[] = [];
  const copies = new Set(run.evidenceFiles.filter((f) => !f.includes('/')));
  const text = async (fs: Project['fs'], path: string): Promise<string | undefined> => {
    const read = await fs.readText(path);
    return read.ok ? read.value.replace(/\r\n/gu, '\n') : undefined;
  };
  if (!copies.has(fileName(resolved.primary.file))) {
    problems.push(`it holds no copy of ${resolved.primary.file}, so nothing shows which code it encoded`);
  }
  const runFs = deps.fileSystem(run.dir);
  for (const name of [...copies].filter((c) => resolved.files.some((f) => fileName(f) === c))) {
    const live = resolved.files.filter((f) => fileName(f) === name);
    const copy = await text(runFs, name);
    const same = await Promise.all(live.map(async (f) => copy !== undefined && (await text(project.fs, f)) === copy));
    if (!same.includes(true)) {
      problems.push(`its copy of ${name} differs from ${live.join(' and ')}`);
    }
  }
  problems.push(...unquotedRuleLines(run.input, resolved.rule).map((line) => `INPUT.md does not quote "${line}"`));
  return problems;
}

function counterexample(run: BreezeRun, regressionTest: string | undefined): Counterexample {
  return { inputs: run.witness ?? 'see REPORT.md', ...(regressionTest === undefined ? {} : { regressionTest }) };
}

/** Validates one Breeze run and copies its evidence, with the current hashes, into the manifest. */
export async function record(inv: Invocation, deps: Deps): Promise<ExitCode> {
  const [runDir = ''] = inv.positionals;
  const opened = await open(deps, inv.flags.get('config'));
  if (opened === undefined) {
    return EXIT.usage;
  }
  const { project, analysis } = opened;
  const options = await readOptions(inv, project);
  if (typeof options === 'string') {
    deps.output.err(options);
    return EXIT.usage;
  }
  const copy = await locateCodeProof(deps, project, inv.flags.get('code-proof'));
  if (!copy.ok) {
    deps.output.err(copy.error);
    return EXIT.usage;
  }
  const mismatch = copy.value === undefined ? 'no code-proof copy found to confirm the pinned commit with.' : pinMismatch(project, copy.value);
  if (mismatch !== undefined && !inv.flags.has('any-code-proof')) {
    deps.output.err(`Not recorded: ${mismatch} ${PIN_FIX} To record with this copy anyway, pass --any-code-proof.`);
    return EXIT.usage;
  }
  const absoluteRun = deps.fileSystem(deps.cwd).absolute(runDir);
  if (`${absoluteRun}/`.startsWith(`${project.fs.absolute(EVIDENCE_DIR)}/`)) {
    deps.output.err(`Not recorded: ${runDir} is recorded evidence, not a Breeze run. Evidence comes only from a run of the rule on the current code: prove it again.`);
    return EXIT.usage;
  }
  const run = await deps.breeze.read(absoluteRun);
  if (!run.ok) {
    deps.output.err([`Not recorded: ${runDir} is not a complete Breeze run.`, ...run.error.map((p) => `  - ${p}`)].join('\n'));
    return EXIT.fail;
  }
  const rule = findRule(analysis, run.value, inv.flags.get('rule'));
  if (typeof rule === 'string') {
    deps.output.err(rule);
    return EXIT.usage;
  }
  const key = ruleKey(rule);
  const resolved = analysis.resolved.get(key);
  if (resolved === undefined) {
    const at = `${rule.location.file}:${rule.location.line}: `;
    const problems = analysis.problems.map(formatProblem).filter((p) => p.startsWith(at));
    deps.output.err([`Not recorded: ${key} does not resolve to a domain function.`, ...problems.map((p) => `  ${p}`)].join('\n'));
    return EXIT.fail;
  }
  const expected = bareName(resolved.primary.qualifiedPath.join('.'));
  if (bareName(run.value.entryFunction) !== expected) {
    deps.output.err(`Not recorded: the run proves ${run.value.entryFunction}, but ${key} is about ${expected}.`);
    return EXIT.fail;
  }
  const stale = await provenance(deps, project, run.value, resolved);
  if (stale.length > 0) {
    deps.output.err(
      [`Not recorded: the run is not about ${key} as it is now:`, ...stale.map((p) => `  - ${p}`), 'Prove the rule again on the current code and rule text.'].join('\n'),
    );
    return EXIT.fail;
  }
  if (options.regressionTest !== undefined && run.value.result !== 'refuted') {
    deps.output.err(`--regression-test is for a counterexample, and this run's result is ${run.value.result}.`);
    return EXIT.usage;
  }
  const path = evidencePath(rule.symbol, rule.ruleId);
  const evidence = run.value.evidenceFiles;
  const copied = await project.fs.replaceDir(absoluteRun, path, (f) => evidence.includes(f));
  const entry: Entry = {
    schemaVersion: ENTRY_SCHEMA_VERSION,
    symbol: rule.symbol,
    language: resolved.primary.language,
    file: resolved.primary.file,
    ruleId: rule.ruleId,
    rule: rule.text,
    pattern: rule.pattern,
    ...resolved.hashes,
    result: run.value.result,
    outcome: run.value.outcome,
    ...(run.value.result === 'refuted' ? { counterexample: counterexample(run.value, options.regressionTest) } : {}),
    lane: 'breeze',
    ...(run.value.theorem === undefined ? {} : { theorem: run.value.theorem }),
    codeProofCommit: copy.value?.commit ?? 'unknown',
    leanToolchain: (copy.value === undefined ? undefined : deps.toolchain(copy.value.breeze)) ?? 'unknown',
    evidencePath: path,
    recordedAt: deps.clock.now(),
    ...(options.duration === undefined ? {} : { durationSeconds: options.duration }),
  };
  const written = copied.ok ? await project.fs.writeText(`${path}/${ENTRY_FILE}`, `${json(encodeEntry(entry))}\n`) : copied;
  if (!written.ok) {
    deps.output.err(`Not recorded: cannot write ${written.error.path}: ${written.error.message}`);
    return EXIT.usage;
  }
  if (inv.flags.has('json')) {
    deps.output.out(json(encodeEntry(entry)));
    return EXIT.pass;
  }
  const next =
    entry.result === 'refuted' && options.regressionTest === undefined
      ? ['Write a regression test for the counterexample and record again with --regression-test <path>.']
      : entry.result === 'inconclusive'
        ? ['Enforced mode fails on inconclusive evidence until a reviewer signs it off.']
        : [];
  deps.output.out(
    [
      `Recorded ${key}: ${STATE_TEXT[entry.result]} (${entry.outcome}).`,
      ...(entry.counterexample === undefined ? [] : [`Counterexample: ${entry.counterexample.inputs}`]),
      `Evidence: ${path}/ (${plural(evidence.length, 'file')}). Commit it with the change.`,
      ...next,
    ].join('\n'),
  );
  return EXIT.pass;
}
