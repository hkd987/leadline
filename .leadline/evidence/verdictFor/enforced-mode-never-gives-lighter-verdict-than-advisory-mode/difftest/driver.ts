// Native driver for the native-run check: the unchanged verdictFor from
// packages/core/src/state.ts, run by Node on every case of cases.txt. A case is
// `s so`: the state (its index in STATES; any other index is a string outside them)
// and signedOff (0 false, anything else true). It prints `[s so] => a b`, the verdicts
// in advisory and in enforced mode (-1 for undefined), or `=> FAULT` if a call throws.
// The repository root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { verdictFor, STATES } = (await import(resolve(root, 'packages/core/src/state.ts'))) as {
  verdictFor: (state: string, mode: string, signedOff: boolean) => number | undefined;
  STATES: readonly string[];
};
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const [s = 0, so = 0] = line.split(' ').map(Number);
  const state = STATES[s] ?? `state${s}`;
  let res: string;
  try {
    const a = verdictFor(state, 'advisory', so !== 0) ?? -1;
    const b = verdictFor(state, 'enforced', so !== 0) ?? -1;
    res = `${a} ${b}`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${s} ${so}] => ${res}`);
}
