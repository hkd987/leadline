import { assess, summarize } from '@leadline/core';
import type { Invocation } from '../args.ts';
import type { ExitCode } from '../commands.ts';
import { EXIT } from '../commands.ts';
import type { Deps } from '../deps.ts';
import { currentHashes, open } from '../project.ts';
import { assessmentJson, columns, compareText, countText, detail, json, plural } from '../report.ts';

/** Rules, evidence and states, from hashes alone; nothing is re-checked. */
export async function status(inv: Invocation, deps: Deps): Promise<ExitCode> {
  const opened = await open(deps, inv.flags.get('config'));
  if (opened === undefined) {
    return EXIT.usage;
  }
  const { project, analysis } = opened;
  const assessments = assess({ rules: analysis.rules, current: currentHashes(analysis), entries: analysis.entries, rechecks: new Map() });
  const functions = [...analysis.facts].sort(([a], [b]) => compareText(a, b)).map(([symbol, facts]) => {
    const states = assessments.filter((a) => a.rule !== undefined && (a.rule.symbol === symbol || a.rule.alsoProves.includes(symbol))).map((a) => a.state);
    return { symbol, id: facts.id, file: facts.file, line: facts.line, rules: states.length, states: summarize(states) };
  });
  const mode = project.config.policy.mode;
  if (inv.flags.has('json')) {
    deps.output.out(
      json({
        schemaVersion: 1,
        mode,
        summary: summarize(assessments.map((a) => a.state)),
        functions,
        rules: assessments.map((a) => assessmentJson(a)),
        problems: analysis.problems,
      }),
    );
    return EXIT.pass;
  }
  deps.output.out(
    [
      `Leadline status (${mode} mode; from hashes, nothing re-checked)`,
      '',
      `Rules: ${assessments.length} (${countText(assessments.map((a) => a.state))})`,
      ...columns(assessments.map((a) => [a.state, a.key, detail(a)])).map((l) => `  ${l}`),
      '',
      `Functions: ${functions.length}`,
      ...columns(functions.map((f) => [f.symbol, `${f.file}:${f.line}`, `${plural(f.rules, 'rule')}, ${f.states.proved} proved`])).map((l) => `  ${l}`),
      ...(analysis.problems.length > 0 ? ['', `Problems: ${analysis.problems.length}; run "leadline lint" for details.`] : []),
    ].join('\n'),
  );
  return EXIT.pass;
}
