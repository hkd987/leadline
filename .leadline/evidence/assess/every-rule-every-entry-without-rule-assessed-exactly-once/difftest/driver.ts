// Native driver for the native-run check: the unchanged assess from
// packages/core/src/state.ts, run by Node on every case of cases.txt. A case is
// `nr ne rk_1 .. rk_nr ek_1 .. ek_ne`: the keys of the rules and of the entries, each a
// number k ≥ 0 standing for the symbol `k` followed by k in six digits and the rule id
// `r` (so the keys sort as the numbers do). Every other rule has current hashes equal to
// its entry's, and no re-check has run, so the states vary. It prints
// `[case] => m k_1 .. k_m`, the number of assessments and their keys in order, or
// `=> FAULT` if the call throws. The repository root comes from LEADLINE_REPO (set by
// run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

interface Keyed {
  readonly symbol: string;
  readonly ruleId: string;
}
const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { assess } = (await import(resolve(root, 'packages/core/src/state.ts'))) as {
  assess: (input: {
    rules: readonly Keyed[];
    current: ReadonlyMap<string, { sourceHash: string; ruleHash: string }>;
    entries: readonly Keyed[];
    rechecks: ReadonlyMap<string, string>;
  }) => readonly { key: string }[];
};
const symbol = (k: number): string => `k${String(k).padStart(6, '0')}`;
const keyOf = (key: string): number => Number(key.slice(1, key.indexOf('#')));
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line.split(' ').map(Number);
  const nr = xs[0] ?? 0;
  const ne = xs[1] ?? 0;
  const rk = xs.slice(2, 2 + nr);
  const ek = xs.slice(2 + nr, 2 + nr + ne);
  const rules = rk.map((k) => ({ symbol: symbol(k), ruleId: 'r', alsoProves: [], pattern: 'total', text: '', assumes: [], scenarios: [] }));
  const entries = ek.map((k) => ({ symbol: symbol(k), ruleId: 'r', sourceHash: 's', ruleHash: 'h', result: 'proved' }));
  const current = new Map(rk.filter((_, i) => i % 2 === 0).map((k) => [`${symbol(k)}#r`, { sourceHash: 's', ruleHash: 'h' }]));
  let res: string;
  try {
    const out = assess({ rules, current, entries, rechecks: new Map() });
    res = [out.length, ...out.map((a) => keyOf(a.key))].join(' ');
  } catch {
    res = 'FAULT';
  }
  console.log(`[${line}] => ${res}`);
}
