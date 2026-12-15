// Native driver for the native-run check: the unchanged symbolDir from
// packages/core/src/paths.ts, run by Node on every case of cases.txt. A case is a
// string as UTF-16 code units; it prints `[units] => sd=<folder name>` (code units,
// comma-separated), or `=> FAULT` if the call throws. The repository root comes from
// LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { symbolDir } = (await import(resolve(root, 'packages/core/src/paths.ts'))) as {
  symbolDir: (symbol: string) => string;
};
const units = (s: string): string => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i)).join(',');
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line === 'empty' ? [] : line.split(' ').map(Number);
  let res: string;
  try {
    res = `sd=${units(symbolDir(String.fromCharCode(...xs)))}`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${xs.join(' ')}] => ${res}`);
}
