import type { Entry, Recheck } from '@leadline/core';
import { FAIL, assess, evaluatePolicy, ruleKey, summarize, verdictFor, verdictName } from '@leadline/core';
import type { DifftestRunner, ProofChecker, ReplayRunner } from '@leadline/ports';
import type { Invocation } from '../args.ts';
import type { ExitCode } from '../commands.ts';
import { EXIT } from '../commands.ts';
import type { Deps } from '../deps.ts';
import type { Project } from '../project.ts';
import { PIN_FIX, currentHashes, locateCodeProof, open, pinMismatch } from '../project.ts';
import { SCOPE_NOTE, assessmentJson, columns, countText, detail, formatProblem, isError, json, plural } from '../report.ts';

interface Checked {
  readonly recheck: Recheck;
  readonly notes: readonly string[];
  /** Every check came from the cache of passes on this machine. */
  readonly cached: boolean;
}

interface Tools {
  readonly checker: ProofChecker;
  readonly replayer: ReplayRunner;
  readonly difftester: DifftestRunner;
}

/** A fresh entry to re-check, with the files its source hash covers. */
interface Target {
  readonly entry: Entry;
  readonly files: readonly string[];
}

/**
 * Re-checks one entry: every Verify*.lean must pass code-proof's checker with the recorded verdict and
 * theorem, the differential test must still agree with the live code, and a counterexample must replay.
 */
async function recheckEntry({ entry, files: liveFiles }: Target, project: Project, { checker, replayer, difftester }: Tools): Promise<Checked | string> {
  const files = await project.fs.glob([`${entry.evidencePath}/Verify*.lean`]);
  const expected = entry.result === 'refuted' ? 'refutation' : 'proof';
  const failures: string[] = [];
  const theorems: string[] = [];
  let cached = files.length > 0;
  for (const file of files) {
    const outcome = await checker.check(project.fs.absolute(file));
    if (outcome.kind === 'unavailable') {
      return outcome.reason;
    }
    cached &&= outcome.kind === 'passed' && outcome.cached === true;
    if (outcome.kind === 'failed') {
      failures.push(`${file}: ${outcome.reason}`);
    } else if (outcome.verdict === expected) {
      theorems.push(outcome.theorem);
    } else {
      failures.push(`${file} checks as a ${outcome.verdict}, but the entry records ${entry.result}`);
    }
  }
  if (files.length === 0) {
    failures.push('the evidence holds no Verify.lean');
  } else if (failures.length === 0 && !theorems.includes(entry.theorem ?? '')) {
    failures.push(`the checked files prove ${theorems.join(', ')}, but the entry names ${entry.theorem ?? 'no theorem'}`);
  }
  const notes: string[] = [];
  const difftest = await difftester.run(project.fs.absolute(entry.evidencePath), project.root, liveFiles.map((f) => project.fs.absolute(f)));
  if (difftest.kind === 'disagreed') {
    failures.push(`the differential test disagrees with the live code: ${difftest.detail}`);
  } else if (difftest.kind === 'failed') {
    failures.push(`the differential test did not run to the end: ${difftest.reason}`);
  } else if (difftest.kind === 'not-checkable') {
    notes.push(`differential test not checkable here: ${difftest.reason}`);
  } else if (difftest.kind === 'none' && entry.result === 'proved') {
    notes.push('no differential test in the evidence: nothing compares the model with the live code');
  }
  cached &&= difftest.kind === 'none' || (difftest.kind === 'agreed' && difftest.cached === true);
  if (entry.result === 'refuted') {
    const replay = await replayer.replay(project.fs.absolute(entry.evidencePath), project.root);
    if (replay.kind === 'reproduced') {
      notes.push('the counterexample replays');
    } else if (replay.kind === 'not-reproduced') {
      failures.push('the counterexample no longer reproduces');
    } else {
      notes.push(`replay not run: ${replay.reason}`);
    }
  }
  return { recheck: failures.length === 0 ? 'passed' : 'failed', notes: [...failures, ...notes], cached };
}

/** Runs `work` on every item, at most `limit` at a time, and returns the results in item order. */
async function inParallel<T, R>(items: readonly T[], limit: number, work: (item: T) => Promise<R>): Promise<R[]> {
  const results: R[] = [];
  let next = 0;
  const worker = async (): Promise<void> => {
    for (let i = next++; i < items.length; i = next++) {
      results[i] = await work(items[i] as T);
    }
  };
  await Promise.all(Array.from({ length: Math.min(limit, items.length) }, worker));
  return results;
}

/** Where passed checks are remembered: `$XDG_CACHE_HOME/leadline`, else `~/.cache/leadline`. */
function cacheDir(deps: Deps): string | undefined {
  const { XDG_CACHE_HOME: xdg, HOME: home } = deps.env;
  const root = xdg !== undefined && xdg !== '' ? xdg : home === undefined ? undefined : `${home}/.cache`;
  return root === undefined ? undefined : `${root}/leadline/rechecks`;
}

/** Checks the manifest is complete and fresh, re-checks the evidence, and applies the policy. */
export async function verify(inv: Invocation, deps: Deps): Promise<ExitCode> {
  const opened = await open(deps, inv.flags.get('config'));
  if (opened === undefined) {
    return EXIT.usage;
  }
  const { project, analysis } = opened;
  const current = currentHashes(analysis);
  const before = assess({ rules: analysis.rules, current, entries: analysis.entries, rechecks: new Map() });
  let targets = before.flatMap((a): Target[] => {
    const resolved = analysis.resolved.get(a.key);
    return a.entry !== undefined && resolved !== undefined && (a.state === 'proved' || a.state === 'refuted') ? [{ entry: a.entry, files: resolved.files }] : [];
  });
  const fresh = targets.length;
  const since = inv.flags.get('changed-since');
  if (since !== undefined) {
    const changed = await deps.git(project.root).changedFiles(since);
    if (!changed.ok) {
      deps.output.err(changed.error);
      return EXIT.usage;
    }
    targets = targets.filter((t) => changed.value.some((f) => f.startsWith(`${t.entry.evidencePath}/`)));
  }
  const skip = inv.flags.has('no-recheck');
  const jobsFlag = inv.flags.get('jobs');
  if (jobsFlag !== undefined && !/^[1-9]\d*$/u.test(jobsFlag)) {
    deps.output.err(`--jobs takes a whole number of at least 1; got "${jobsFlag}".`);
    return EXIT.usage;
  }
  const jobs = jobsFlag === undefined ? deps.cpus : Number(jobsFlag);
  const rechecks = new Map<string, Recheck>();
  const notes = new Map<string, readonly string[]>();
  let cachedCount = 0;
  if (!skip && targets.length > 0) {
    const copy = await locateCodeProof(deps, project, inv.flags.get('code-proof'));
    const found = copy.ok ? copy.value : undefined;
    if (found === undefined) {
      deps.output.err(
        `${copy.ok ? 'No code-proof checkout found to re-check the evidence with.' : copy.error} Pass --code-proof <dir>, set LEADLINE_CODE_PROOF, or run with --no-recheck to compare hashes only.`,
      );
      return EXIT.usage;
    }
    const mismatch = pinMismatch(project, found);
    if (mismatch !== undefined) {
      deps.output.err(`Warning: ${mismatch} The re-check may not match CI, which uses the pinned commit. ${PIN_FIX}`);
    }
    // Passes are remembered only for a copy whose commit is known: the commit is part of their key.
    const dir = cacheDir(deps);
    const cache = inv.flags.has('no-cache') || found.commit === undefined || dir === undefined ? undefined : { dir, codeProofCommit: found.commit };
    const tools: Tools = { checker: deps.checker(found.breeze, cache), replayer: deps.replayer(found.breeze), difftester: deps.difftester(found.breeze, cache) };
    const checked = await inParallel(targets, jobs, async (target) => ({ entry: target.entry, result: await recheckEntry(target, project, tools) }));
    for (const { entry, result } of checked) {
      if (typeof result === 'string') {
        deps.output.err(`Cannot re-check ${entry.evidencePath}: ${result}. Install Lean with elan, or run with --no-recheck to compare hashes only.`);
        return EXIT.usage;
      }
      const key = ruleKey(entry);
      rechecks.set(key, result.recheck);
      notes.set(key, result.notes);
      cachedCount += result.cached ? 1 : 0;
    }
  }
  const mode = project.config.policy.mode;
  const results = assess({ rules: analysis.rules, current, entries: analysis.entries, rechecks }).map((a) => ({
    a,
    verdict: verdictFor(a.state, mode, a.entry?.signOff !== undefined),
    notes: notes.get(a.key) ?? [],
  }));
  const verdict = evaluatePolicy([...results.map((r) => r.verdict), ...(analysis.problems.some(isError) ? [FAIL] : [])]);
  const recheckText = skip
    ? 'Re-check skipped (--no-recheck): hashes were compared, but no proof was re-checked.'
    : `Re-checked ${rechecks.size} of ${fresh} fresh entries${
        cachedCount === 0 ? '' : ` (${cachedCount} passed before on this machine with the same files, code-proof commit and Lean; --no-cache runs them again)`
      }${since === undefined ? '' : `; the rest are unchanged since ${since}`}.`;
  if (inv.flags.has('json')) {
    deps.output.out(
      json({
        schemaVersion: 1,
        mode,
        verdict: verdictName(verdict),
        summary: summarize(results.map((r) => r.a.state)),
        recheck: { skipped: skip, rechecked: rechecks.size, cached: cachedCount, fresh, ...(since === undefined ? {} : { changedSince: since }) },
        results: results.map((r) => assessmentJson(r.a, { verdict: verdictName(r.verdict), notes: r.notes })),
        problems: analysis.problems,
      }),
    );
  } else {
    deps.output.out(
      [
        `Leadline verify (${mode} mode)`,
        '',
        ...(results.length === 0 ? ['No rules tagged @proves yet.'] : columns(results.map((r) => [r.a.state, r.a.key, detail(r.a, r.notes)])).map((l) => `  ${l}`)),
        ...(analysis.problems.length > 0 ? ['', 'Problems:', ...analysis.problems.map((p) => `  ${formatProblem(p)}`)] : []),
        '',
        `${plural(results.length, 'rule')}: ${countText(results.map((r) => r.a.state))}. Verdict: ${verdictName(verdict)}.`,
        recheckText,
        SCOPE_NOTE,
      ].join('\n'),
    );
  }
  return verdict === FAIL ? EXIT.fail : EXIT.pass;
}
