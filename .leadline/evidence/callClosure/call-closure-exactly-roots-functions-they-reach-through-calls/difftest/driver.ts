// Native driver for the native-run check: the unchanged callClosure from
// packages/core/src/symbols.ts, run by Node on every case of cases.txt. Each case
// gives the callees of each code (or that the code is not a key of the map) and
// the roots; codes stand for the ids in WORDS, which are in `.sort()` order. It
// prints `[case] => codes of the result`, or `=> FAULT` if the call throws. The
// repository root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const core = (await import(resolve(root, 'packages/core/src/symbols.ts'))) as {
  callClosure: (roots: readonly string[], calls: ReadonlyMap<string, readonly string[]>) => readonly string[];
};
const WORDS = ['', 'A', 'Fees.lateFee', 'a', 'a#b', 'b', 'calc', 'src/x.ts#f', 'z', 'é'];
if ([...WORDS].sort().join('\u0000') !== WORDS.join('\u0000')) {
  console.error('WORDS is not in .sort() order');
  process.exit(2);
}
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const [left = '', right = ''] = line.split(';');
  const xs = left.trim().split(' ').filter((s) => s.length > 0).map(Number);
  const roots = right.trim().split(' ').filter((s) => s.length > 0).map((c) => WORDS[Number(c)] ?? '?');
  let at = 0;
  const next = (): number => xs[at++] ?? 0;
  const m = next();
  const calls = new Map<string, string[]>();
  for (let v = 0; v < m; v++) {
    const deg = next();
    if (deg < 0) continue;
    calls.set(WORDS[v] ?? '?', Array.from({ length: deg }, () => WORDS[next()] ?? '?'));
  }
  let res: string;
  try {
    res = core.callClosure(roots, calls).map((id) => WORDS.indexOf(id)).join(' ');
  } catch {
    res = 'FAULT';
  }
  console.log(`[${line}] => ${res === '' ? '-' : res}`);
}
