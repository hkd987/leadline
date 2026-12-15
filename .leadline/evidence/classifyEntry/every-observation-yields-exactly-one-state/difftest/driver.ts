// Native driver for the native-run check: the unchanged classifyEntry from
// packages/core/src/state.ts, run by Node on every case of cases.txt. A case is
// `kind hasCurrent curSrc curRule hasEntry entSrc entRule recheck result` (codes as in
// Verify.lean; a hash n is the string `h<n>`); it prints `[case] => <state code>`,
// the state's position in STATES, or `=> FAULT` if the call throws. The repository
// root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const core = (await import(resolve(root, 'packages/core/src/state.ts'))) as {
  STATES: readonly string[];
  classifyEntry: (observation: unknown) => string;
};
const RECHECK = ['passed', 'failed', 'not-run'];
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line.split(' ').map(Number);
  const [kind, hasCurrent, curSrc, curRule, hasEntry, entSrc, entRule, recheck, result] = xs as [
    number, number, number, number, number, number, number, number, number,
  ];
  const entry = { sourceHash: `h${entSrc}`, ruleHash: `h${entRule}`, result: core.STATES[result] };
  const observation =
    kind === 1
      ? { kind: 'orphan', entry }
      : {
          kind: 'rule',
          current: hasCurrent === 1 ? { sourceHash: `h${curSrc}`, ruleHash: `h${curRule}` } : undefined,
          entry: hasEntry === 1 ? entry : undefined,
          recheck: RECHECK[recheck],
        };
  let res: string;
  try {
    res = String(core.STATES.indexOf(core.classifyEntry(observation)));
  } catch {
    res = 'FAULT';
  }
  console.log(`[${xs.join(' ')}] => ${res}`);
}
