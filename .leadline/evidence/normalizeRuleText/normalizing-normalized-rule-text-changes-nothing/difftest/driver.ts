// Native driver for the native-run check: the unchanged normalizeRuleText from
// packages/core/src/text.ts, run by Node on every case of cases.txt. A case is a
// string as UTF-16 code units; it prints `[units] => u=<first result> w=<second result>`
// (code units, comma-separated), `=> NOT-NFC` if the input is not in NFC (the
// encoding stands for NFC text), or `=> FAULT` if a call throws. The repository root
// comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { normalizeRuleText } = (await import(resolve(root, 'packages/core/src/text.ts'))) as {
  normalizeRuleText: (text: string) => string;
};
const units = (s: string): string => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i)).join(',');
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line === 'empty' ? [] : line.split(' ').map(Number);
  const s = String.fromCharCode(...xs);
  let res: string;
  try {
    const u = normalizeRuleText(s);
    res = s.normalize('NFC') === s ? `u=${units(u)} w=${units(normalizeRuleText(u))}` : 'NOT-NFC';
  } catch {
    res = 'FAULT';
  }
  console.log(`[${xs.join(' ')}] => ${res}`);
}
