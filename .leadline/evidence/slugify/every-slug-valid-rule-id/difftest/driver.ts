// Native driver for the native-run check: the unchanged slugify and isRuleId from
// packages/core/src/text.ts, run by Node on every case of cases.txt. A case is a string as
// UTF-16 code units ("empty" is the empty string). For each case it prints
// `[units] => slug=<slug's units, comma-separated> ok=<isRuleId(slug)>`, or `=> FAULT` if a call
// throws, and writes to the file named by its second argument the line
// `<units>|<units of text.normalize('NFKD').replace(/\p{M}/gu, '').toLowerCase()>`: the input of
// the encoding, which starts after those three steps. The repository root comes from
// LEADLINE_REPO (set by run.sh).
import { readFileSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { slugify, isRuleId } = (await import(resolve(root, 'packages/core/src/text.ts'))) as {
  slugify: (text: string) => string;
  isRuleId: (id: string) => boolean;
};
const codes = (s: string): number[] => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i));
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
const leanCases: string[] = [];
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line === 'empty' ? [] : line.split(' ').map(Number);
  const s = String.fromCharCode(...xs);
  const prepared = s.normalize('NFKD').replace(/\p{M}/gu, '').toLowerCase();
  leanCases.push(`${xs.join(' ')}|${codes(prepared).join(' ')}`);
  let res: string;
  try {
    const slug = slugify(s);
    res = `slug=${codes(slug).join(',')} ok=${String(isRuleId(slug))}`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${xs.join(' ')}] => ${res}`);
}
writeFileSync(process.argv[3] ?? 'lean-cases.txt', `${leanCases.join('\n')}\n`);
