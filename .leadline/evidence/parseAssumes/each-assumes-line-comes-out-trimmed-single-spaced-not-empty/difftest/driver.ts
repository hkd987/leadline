// Native driver for the native-run check: the unchanged parseAssumes from
// packages/core/src/text.ts, run by Node on every case of cases.txt. A case is a description as
// UTF-16 code units ("empty" is the empty string). For each case it prints
// `[units] => lines=<units of each result, comma-separated, results separated by ;>`, or
// `=> FAULT` if the call throws, and writes to the file named by its second argument the line
// `<units>|<oracle>`: for each line the code keeps (trimmed, starting with `assumes:` in any
// case), the length of `line.replace(ASSUMES, '').normalize('NFC')` and then its units. Those are
// the values the encoding's HAVOC takes (it does not model `normalize('NFC')`). The repository
// root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { parseAssumes } = (await import(resolve(root, 'packages/core/src/text.ts'))) as {
  parseAssumes: (description: string) => readonly string[];
};
const ASSUMES = /^assumes:\s*/iu;
const codes = (s: string): number[] => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i));
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
const leanCases: string[] = [];
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line === 'empty' ? [] : line.split(' ').map(Number);
  const s = String.fromCharCode(...xs);
  const oracle: number[] = [];
  for (const l of s.split(/\r?\n/u).map((x) => x.trim())) {
    if (ASSUMES.test(l)) {
      const nfc = l.replace(ASSUMES, '').normalize('NFC');
      oracle.push(nfc.length, ...codes(nfc));
    }
  }
  leanCases.push(`${xs.join(' ')}|${oracle.join(' ')}`);
  let res: string;
  try {
    res = `lines=${parseAssumes(s).map((r) => codes(r).join(',')).join(';')}`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${xs.join(' ')}] => ${res}`);
}
writeFileSync(process.argv[3] ?? 'lean-cases.txt', `${leanCases.join('\n')}\n`);
