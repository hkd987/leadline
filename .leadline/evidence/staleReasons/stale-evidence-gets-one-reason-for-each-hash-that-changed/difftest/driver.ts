// Native driver for the native-run check: the unchanged staleReasons from
// packages/core/src/state.ts, run by Node on every case of cases.txt. A case is
// `es er cs cr`: the entry's source and rule hashes and the current ones, each the
// string `sha256:<number>`. It prints `[es er cs cr] => n c0 c1`: the number of
// reasons and their codes ('the function or a function it calls changed' 1, 'the rule
// or its Assumes: lines changed' 2, anything else -1), padded with 0 to two codes as
// the encoding's array `r` is; or `=> FAULT` if the call throws. The repository root
// comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { staleReasons } = (await import(resolve(root, 'packages/core/src/state.ts'))) as {
  staleReasons: (entry: { sourceHash: string; ruleHash: string }, current: { sourceHash: string; ruleHash: string }) => readonly string[];
};
const CODES: Readonly<Record<string, number>> = {
  'the function or a function it calls changed': 1,
  'the rule or its Assumes: lines changed': 2,
};
const hash = (n: number): string => `sha256:${n}`;
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const [es = 0, er = 0, cs = 0, cr = 0] = line.split(' ').map(Number);
  let res: string;
  try {
    const reasons = staleReasons({ sourceHash: hash(es), ruleHash: hash(er) }, { sourceHash: hash(cs), ruleHash: hash(cr) });
    const codes = reasons.map((r) => CODES[r] ?? -1);
    while (codes.length < 2) codes.push(0);
    res = `${reasons.length} ${codes.join(' ')}`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${es} ${er} ${cs} ${cr}] => ${res}`);
}
