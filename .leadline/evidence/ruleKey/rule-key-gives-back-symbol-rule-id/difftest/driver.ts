// Native driver for the native-run check: the unchanged ruleKey from
// packages/core/src/gherkin.ts, run by Node on every case of cases.txt. A case is the
// symbol's UTF-16 code units, `|`, and the rule id's; it prints
// `[case] => key=<key> sym=<before the last #> id=<after it>` (code units, comma-separated;
// `split=none` if the key holds no #), or `=> FAULT` if the call throws. The split is the
// harness's, as in Verify.lean. The repository root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { ruleKey } = (await import(resolve(root, 'packages/core/src/gherkin.ts'))) as {
  ruleKey: (rule: { readonly symbol: string; readonly ruleId: string }) => string;
};
const units = (s: string): string => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i)).join(',');
const nums = (part: string): number[] => part.split(' ').filter((x) => x.length > 0).map(Number);
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const [a = '', b = ''] = line.split('|');
  const s = nums(a);
  const r = nums(b);
  let res: string;
  try {
    const key = ruleKey({ symbol: String.fromCharCode(...s), ruleId: String.fromCharCode(...r) });
    const p = key.lastIndexOf('#');
    const split = p < 0 ? 'split=none' : `sym=${units(key.slice(0, p))} id=${units(key.slice(p + 1))}`;
    res = `key=${units(key)} ${split}`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${s.join(' ')} | ${r.join(' ')}] => ${res}`);
}
