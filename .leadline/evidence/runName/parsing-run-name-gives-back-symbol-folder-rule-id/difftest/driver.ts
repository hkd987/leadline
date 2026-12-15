// Native driver for the native-run check: the unchanged runName and parseRunName from
// packages/core/src/paths.ts, run by Node on every case of cases.txt. A case is a symbol
// and a rule id as UTF-16 code units, separated by ` ; `; it prints
// `[symbol ; rule id] => name=<run name> dir=<symbol folder> id=<rule id>` for the parse of
// the run name (code units, comma-separated), `... parsed=none` when the parse gives
// `undefined`, or `=> FAULT` if a call throws. The repository root comes from LEADLINE_REPO
// (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { runName, parseRunName } = (await import(resolve(root, 'packages/core/src/paths.ts'))) as {
  runName: (symbol: string, ruleId: string) => string;
  parseRunName: (name: string) => { readonly symbolDir: string; readonly ruleId: string } | undefined;
};
const units = (s: string): string => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i)).join(',');
const parse = (part: string): number[] => (part === 'empty' ? [] : part.split(' ').map(Number));
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const [ts, rs] = line.split(' ; ').map(parse) as [number[], number[]];
  let res: string;
  try {
    const name = runName(String.fromCharCode(...ts), String.fromCharCode(...rs));
    const parsed = parseRunName(name);
    res = `name=${units(name)} ${parsed === undefined ? 'parsed=none' : `dir=${units(parsed.symbolDir)} id=${units(parsed.ruleId)}`}`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${ts.join(' ')} ; ${rs.join(' ')}] => ${res}`);
}
