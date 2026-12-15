// Native driver for the native-run check: the unchanged ruleHashInput from
// packages/core/src/gherkin.ts, run by Node on every case of cases.txt. A case is `nal nas`,
// then the pattern, the symbol, the nal strings of alsoProves, the text and the nas Assumes
// lines, each as UTF-16 code units, separated by `|`. It prints
// `[case] => out=<hash input> dec=<reading>` (code units, comma-separated), or `=> FAULT` if the
// call throws. The reading is the harness's, as `decode` in Verify.lean: split at every line
// break, strip `pattern: `, `proves: ` and `rule: ` from the first three lines and `assumes: `
// from each further one, split the symbols at every space; `dec=none` if that fails. The
// repository root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { ruleHashInput } = (await import(resolve(root, 'packages/core/src/gherkin.ts'))) as {
  ruleHashInput: (rule: unknown) => string;
};
const units = (s: string): string => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i)).join(',');
const many = (ss: readonly string[]): string => `${ss.length}:${ss.map(units).join(';')}`;
const nums = (part: string): number[] => part.split(' ').filter((x) => x.length > 0).map(Number);
const strip = (prefix: string, line: string): string | null =>
  line.startsWith(prefix) ? line.slice(prefix.length) : null;

function reading(h: string): string {
  const lines = h.split('\n');
  const [l0, l1, l2] = lines;
  if (l0 === undefined || l1 === undefined || l2 === undefined) return 'dec=none';
  const p = strip('pattern: ', l0);
  const s = strip('proves: ', l1);
  const t = strip('rule: ', l2);
  const as = lines.slice(3).map((l) => strip('assumes: ', l));
  if (p === null || s === null || t === null || as.some((a) => a === null)) return 'dec=none';
  return `dec=p:${units(p)}/s:${many(s.split(' '))}/t:${units(t)}/a:${many(as as string[])}`;
}

const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const [head = '', ...fields] = line.split('|');
  const [nal = 0, nas = 0] = nums(head);
  const strs = fields.map((f) => String.fromCharCode(...nums(f)));
  let res: string;
  if (strs.length !== nal + nas + 3) {
    res = 'BADCASE';
  } else {
    const rule = {
      pattern: strs[0],
      symbol: strs[1],
      alsoProves: strs.slice(2, nal + 2),
      text: strs[nal + 2],
      assumes: strs.slice(nal + 3),
      ruleId: 'r',
      scenarios: [],
      location: { file: 'f.feature', line: 1 },
    };
    try {
      const h = ruleHashInput(rule);
      res = `out=${units(h)} ${reading(h)}`;
    } catch {
      res = 'FAULT';
    }
  }
  console.log(`[${line}] => ${res}`);
}
