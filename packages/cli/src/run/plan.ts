import type { Assessment } from '@leadline/core';
import { assess, evidencePath, runName } from '@leadline/core';
import type { Invocation } from '../args.ts';
import type { ExitCode } from '../commands.ts';
import { EXIT } from '../commands.ts';
import type { Deps } from '../deps.ts';
import type { Resolved } from '../project.ts';
import { currentHashes, open } from '../project.ts';
import { assessmentJson, columns, formatProblem, isError, json } from '../report.ts';

interface Pending {
  readonly a: Assessment;
  readonly r: Resolved;
}

/** Rules that need a proof attempt: no evidence yet, or evidence for an older rule or function. */
export async function plan(inv: Invocation, deps: Deps): Promise<ExitCode> {
  const opened = await open(deps, inv.flags.get('config'));
  if (opened === undefined) {
    return EXIT.usage;
  }
  const { project, analysis } = opened;
  const assessments = assess({ rules: analysis.rules, current: currentHashes(analysis), entries: analysis.entries, rechecks: new Map() });
  let pending: readonly Pending[] = assessments.flatMap((a) => {
    const r = analysis.resolved.get(a.key);
    return r !== undefined && (a.state === 'missing' || a.state === 'stale') ? [{ a, r }] : [];
  });
  const since = inv.flags.get('since');
  if (since !== undefined) {
    const changed = await deps.git(project.root).changedFiles(since);
    if (!changed.ok) {
      deps.output.err(changed.error);
      return EXIT.usage;
    }
    const files = new Set(changed.value);
    pending = pending.filter(({ r }) => [r.rule.location.file, ...r.files].some((f) => files.has(f)));
  }
  const code = analysis.problems.some(isError) ? EXIT.fail : EXIT.pass;
  if (inv.flags.has('json')) {
    deps.output.out(
      json({
        schemaVersion: 1,
        budgetMinutesPerRule: project.config.budgetMinutesPerRule,
        pending: pending.map(({ a, r }) =>
          assessmentJson(a, {
            function: { id: r.primary.id, language: r.primary.language, file: r.primary.file, line: r.primary.line },
            files: r.files,
            runName: runName(r.rule.symbol, r.rule.ruleId),
            evidencePath: evidencePath(r.rule.symbol, r.rule.ruleId),
          }),
        ),
        problems: analysis.problems,
      }),
    );
    return code;
  }
  const lines: string[] = [];
  if (pending.length === 0) {
    lines.push(
      since === undefined
        ? 'Nothing to prove: every resolved rule has evidence for its current text and source.'
        : `Nothing to prove among the rules and functions changed since ${since}.`,
    );
  } else {
    lines.push(`Rules that need a proof attempt: ${pending.length}`, '');
    for (const { a, r } of pending) {
      const { file, line } = r.rule.location;
      lines.push(
        `  ${a.state.padEnd(7)}  ${a.key} (${r.rule.pattern})`,
        ...columns([
          ['rule', `${file}:${line}  ${r.rule.text}`],
          ['function', `${r.primary.file}:${r.primary.line}  ${r.primary.id}`],
          ['run as', `.code-proof/breeze/${runName(r.rule.symbol, r.rule.ruleId)}`],
          ...(a.reasons.length > 0 ? [['why', a.reasons.join('; ')]] : []),
        ]).map((l) => `${' '.repeat(11)}${l}`),
        '',
      );
    }
    lines.push(
      `Prove each with the Leadline prove skill (budget ${project.config.budgetMinutesPerRule} minutes a rule), then run "leadline record <run-folder>".`,
    );
  }
  if (analysis.problems.length > 0) {
    lines.push('', 'Problems:', ...analysis.problems.map((p) => `  ${formatProblem(p)}`));
  }
  deps.output.out(lines.join('\n'));
  return code;
}
