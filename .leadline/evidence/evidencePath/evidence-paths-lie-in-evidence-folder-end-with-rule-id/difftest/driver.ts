// Native driver for the native-run check: the unchanged evidencePath from
// packages/core/src/paths.ts, run by Node on every case of cases.txt. A case is a
// symbol and a rule id as UTF-16 code units, separated by ` ; `; it prints
// `[symbol ; rule id] => p=<path>` (code units, comma-separated), or `=> FAULT` if the
// call throws. The repository root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { evidencePath } = (await import(resolve(root, 'packages/core/src/paths.ts'))) as {
  evidencePath: (symbol: string, ruleId: string) => string;
};
const units = (s: string): string => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i)).join(',');
const parse = (part: string): number[] => (part === 'empty' ? [] : part.split(' ').map(Number));
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const [ts, rs] = line.split(' ; ').map(parse) as [number[], number[]];
  let res: string;
  try {
    res = `p=${units(evidencePath(String.fromCharCode(...ts), String.fromCharCode(...rs)))}`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${ts.join(' ')} ; ${rs.join(' ')}] => ${res}`);
}
