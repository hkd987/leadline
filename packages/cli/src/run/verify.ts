import type { Entry, Recheck } from '@leadline/core';
import { FAIL, assess, evaluatePolicy, ruleKey, summarize, verdictFor, verdictName } from '@leadline/core';
import type { ProofChecker, ReplayRunner } from '@leadline/ports';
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
}

/** Re-checks one entry: every Verify*.lean must pass code-proof's checker with the recorded verdict and theorem. */
async function recheckEntry(entry: Entry, project: Project, checker: ProofChecker, replayer: ReplayRunner): Promise<Checked | string> {
  const files = await project.fs.glob([`${entry.evidencePath}/Verify*.lean`]);
  const expected = entry.result === 'refuted' ? 'refutation' : 'proof';
  const failures: string[] = [];
  const theorems: string[] = [];
  for (const file of files) {
    const outcome = await checker.check(project.fs.absolute(file));
    if (outcome.kind === 'unavailable') {
      return outcome.reason;
    }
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
  return { recheck: failures.length === 0 ? 'passed' : 'failed', notes: [...failures, ...notes] };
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
  let targets = before.flatMap((a) => (a.entry !== undefined && (a.state === 'proved' || a.state === 'refuted') ? [a.entry] : []));
  const fresh = targets.length;
  const since = inv.flags.get('changed-since');
  if (since !== undefined) {
    const changed = await deps.git(project.root).changedFiles(since);
    if (!changed.ok) {
      deps.output.err(changed.error);
      return EXIT.usage;
    }
    targets = targets.filter((e) => changed.value.some((f) => f.startsWith(`${e.evidencePath}/`)));
  }
  const skip = inv.flags.has('no-recheck');
  const rechecks = new Map<string, Recheck>();
  const notes = new Map<string, readonly string[]>();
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
    const checker = deps.checker(found.breeze);
    const replayer = deps.replayer(found.breeze);
    for (const entry of targets) {
      const checked = await recheckEntry(entry, project, checker, replayer);
      if (typeof checked === 'string') {
        deps.output.err(`Cannot re-check ${entry.evidencePath}: ${checked}. Install Lean with elan, or run with --no-recheck to compare hashes only.`);
        return EXIT.usage;
      }
      const key = ruleKey(entry);
      rechecks.set(key, checked.recheck);
      notes.set(key, checked.notes);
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
    : `Re-checked ${rechecks.size} of ${fresh} fresh entries${since === undefined ? '' : `; the rest are unchanged since ${since}`}.`;
  if (inv.flags.has('json')) {
    deps.output.out(
      json({
        schemaVersion: 1,
        mode,
        verdict: verdictName(verdict),
        summary: summarize(results.map((r) => r.a.state)),
        recheck: { skipped: skip, rechecked: rechecks.size, fresh, ...(since === undefined ? {} : { changedSince: since }) },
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
