// Native driver for the native-run check: the unchanged summarize from
// packages/core/src/state.ts, run by Node on every case of cases.txt. Each case
// is a list of state codes (positions in STATES); it prints
// `[codes] => proved stale missing refuted inconclusive recheck-failed orphaned unresolved total`,
// or `=> FAULT` if the call throws. A code outside STATES is passed through as
// an unknown string. The repository root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const core = (await import(resolve(root, 'packages/core/src/state.ts'))) as {
  STATES: readonly string[];
  summarize: (states: readonly string[]) => Record<string, number>;
};
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const codes = line === 'empty' ? [] : line.split(' ').map(Number);
  let res: string;
  try {
    const summary = core.summarize(codes.map((c) => core.STATES[c] ?? `unknown-${c}`));
    res = [...core.STATES, 'total'].map((k) => summary[k]).join(' ');
  } catch {
    res = 'FAULT';
  }
  console.log(`[${codes.join(' ')}] => ${res}`);
}
