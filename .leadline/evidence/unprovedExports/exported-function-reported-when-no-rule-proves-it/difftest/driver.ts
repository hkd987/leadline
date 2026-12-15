// Native driver for the native-run check: the unchanged unprovedExports from
// packages/core/src/lint.ts, run by Node on every case of cases.txt. A case is
// `scope mode n ids[0..n) exp[0..n) m pr[0..m)` (codes as in Verify.lean; scope 2 is
// an unknown scope string, exp 2 an `exported` field left undefined, mode 0 advisory
// and 1 enforced, an id n the string `i<n>`). Function k sits in file `f<k>.ts`, so
// each problem's location names its function. It prints `[case] => [k,...]`, the
// functions reported in the order returned, or `=> FAULT` if the call throws. The
// repository root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

interface Problem { readonly location?: { readonly file: string } }
const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { unprovedExports } = (await import(resolve(root, 'packages/core/src/lint.ts'))) as {
  unprovedExports: (scope: unknown, mode: unknown, functions: unknown, proved: ReadonlySet<string>) => readonly Problem[];
};
const SCOPES = ['tagged', 'exported', 'everything'];
const MODES = ['advisory', 'enforced'];
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line.split(' ').map(Number);
  const [scope, mode, n] = xs as [number, number, number];
  const ids = xs.slice(3, 3 + n);
  const exp = xs.slice(3 + n, 3 + 2 * n);
  const m = xs[3 + 2 * n] ?? 0;
  const pr = xs.slice(4 + 2 * n, 4 + 2 * n + m);
  const functions = ids.map((id, k) => ({
    id: `i${id}`, file: `f${k}.ts`, line: k + 1, exported: exp[k] === 2 ? undefined : exp[k] === 1,
  }));
  let res: string;
  try {
    const problems = unprovedExports(SCOPES[scope], MODES[mode], functions, new Set(pr.map((p) => `i${p}`)));
    res = `[${problems.map((p) => Number((p.location?.file ?? '').replace(/^f|\.ts$/gu, ''))).join(',')}]`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${xs.join(' ')}] => ${res}`);
}
