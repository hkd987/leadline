// Native driver for the native-run check: the unchanged evaluatePolicy from
// packages/core/src/state.ts, run by Node on every case of cases.txt. For the
// verdicts v0 … vn it prints `[v0 … vn] => a b`, where a is the policy of the
// first n verdicts and b the policy after the last one is added, or `=> FAULT`
// if a call throws. The repository root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { evaluatePolicy } = (await import(resolve(root, 'packages/core/src/state.ts'))) as {
  evaluatePolicy: (verdicts: readonly number[]) => number;
};
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const vs = line.split(' ').map(Number);
  let res: string;
  try {
    res = `${evaluatePolicy(vs.slice(0, -1))} ${evaluatePolicy(vs)}`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${vs.join(' ')}] => ${res}`);
}
