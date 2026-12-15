// Native driver for the native-run check: the unchanged unquotedRuleLines from
// packages/core/src/text.ts, run by Node on every case of cases.txt. A case is
// `<sep> / <text> / <more> / <rule text> / <Assumes lines>`: strings as UTF-16 code units ("empty"
// is the empty string), the Assumes lines separated by " ; " ("none" for no line), and <sep> `lf`
// when the added lines follow a line break (the longer text is text + '\n' + more) or `none` when
// they do not (text + more, outside pre). For each case it prints
// `[case] => r1=<result for text> r2=<result for the longer text>`, each result its lines'
// units, comma-separated, lines separated by ";", or `=> FAULT` if a call throws. It writes to the
// file named by its second argument the line `<case>|<n>|<longer text>|<candidates>|<kinds>|<rests>`:
// the encoding's input, with the entry of the line that ends at each place 0..nu (kind 1 `Rule`,
// 0 `Assumes`, -1 none, and the text after the prefix), which the encoding does not compute. Up to
// n the entries are the shorter text's lines; above n, the longer text's. The repository root
// comes from LEADLINE_REPO (set by run.sh).
import { readFileSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { unquotedRuleLines, normalizeRuleText } = (await import(resolve(root, 'packages/core/src/text.ts'))) as {
  unquotedRuleLines: (text: string, rule: { text: string; assumes: string[] }) => readonly string[];
  normalizeRuleText: (text: string) => string;
};
const QUOTED_LINE = /^(?:[>*-]\s*)*(?:(rule)|assumes):\s*/iu;
const codes = (s: string): number[] => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i));
const str = (f: string): string => (f === 'empty' ? '' : String.fromCharCode(...f.split(' ').map(Number)));
const fmt = (xs: readonly string[]): string => xs.map((x) => codes(x).join(',')).join(';');

/** The entry of the line of `s` that ends at `e` (a line feed, or the end of `s`). */
function entry(s: string, e: number): [number, string] {
  const start = e === 0 ? 0 : s.lastIndexOf('\n', e - 1) + 1;
  let raw = s.slice(start, e);
  if (e < s.length && raw.endsWith('\r')) raw = raw.slice(0, -1);
  const line = normalizeRuleText(raw);
  const prefix = QUOTED_LINE.exec(line);
  return prefix === null ? [-1, ''] : [prefix[1] === undefined ? 0 : 1, line.slice(prefix[0].length)];
}
const ends = (s: string, e: number): boolean => e === s.length || s.charCodeAt(e) === 10;

const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
const leanCases: string[] = [];
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const [sep, tf, ef, rf, af] = line.split(' / ');
  const t = str(tf ?? 'empty');
  const u = t + (sep === 'lf' ? '\n' : '') + str(ef ?? 'empty');
  const rule = { text: str(rf ?? 'empty'), assumes: af === 'none' || af === undefined ? [] : af.split(' ; ').map(str) };
  const kinds: number[] = [];
  const rests: string[] = [];
  for (let e = 0; e <= u.length; e += 1) {
    const [k, r] = e <= t.length && ends(t, e) ? entry(t, e) : e > t.length && ends(u, e) ? entry(u, e) : [-1, ''];
    kinds.push(k);
    rests.push(codes(r).join(' '));
  }
  const cands = [rule.text, ...rule.assumes].map((x) => codes(x).join(' ')).join(';');
  leanCases.push(`${line}|${t.length}|${codes(u).join(' ')}|${cands}|${kinds.join(' ')}|${rests.join(';')}`);
  let res: string;
  try {
    res = `r1=${fmt(unquotedRuleLines(t, rule))} r2=${fmt(unquotedRuleLines(u, rule))}`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${line}] => ${res}`);
}
writeFileSync(process.argv[3] ?? 'lean-cases.txt', `${leanCases.join('\n')}\n`);
