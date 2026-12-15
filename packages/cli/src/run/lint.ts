import { LANGUAGES, lintFunctions } from '@leadline/core';
import type { Invocation } from '../args.ts';
import type { ExitCode } from '../commands.ts';
import { EXIT } from '../commands.ts';
import type { Deps } from '../deps.ts';
import { open } from '../project.ts';
import { formatProblem, isError, json, plural } from '../report.ts';

/** Problems in feature files and tagged functions; exit 1 on any error. */
export async function lint(inv: Invocation, deps: Deps): Promise<ExitCode> {
  const opened = await open(deps, inv.flags.get('config'));
  if (opened === undefined) {
    return EXIT.usage;
  }
  const { project, analysis } = opened;
  const domainGlobs = LANGUAGES.flatMap((l) => project.config.domain[l] ?? []);
  const problems = [
    ...analysis.problems,
    ...lintFunctions({
      rules: analysis.rules,
      functions: analysis.facts,
      minRulesPerFunction: project.config.policy.minRulesPerFunction,
      inDomain: (path) => deps.matcher.matches(path, domainGlobs),
    }),
  ];
  const code = problems.some(isError) ? EXIT.fail : EXIT.pass;
  if (inv.flags.has('json')) {
    deps.output.out(json({ schemaVersion: 1, rules: analysis.rules.length, functions: analysis.facts.size, problems }));
    return code;
  }
  const errors = problems.filter(isError).length;
  deps.output.out(
    [
      ...problems.map(formatProblem),
      `${plural(analysis.rules.length, 'rule')} on ${plural(analysis.facts.size, 'function')}: ${plural(errors, 'error')}, ${plural(problems.length - errors, 'warning')}.`,
    ].join('\n'),
  );
  return code;
}
