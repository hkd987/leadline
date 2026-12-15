// Native driver for the native-run check: the unchanged verdictName from
// packages/core/src/state.ts, run by Node on every case of cases.txt. A case is
// `x y`, two verdicts; it prints `[x y] => a b`, the codes of their names ('pass' 10,
// 'warn' 11, 'fail' 12, anything else -1), or `=> FAULT` if a call throws. The
// repository root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { verdictName } = (await import(resolve(root, 'packages/core/src/state.ts'))) as {
  verdictName: (verdict: number) => string;
};
const CODES: Readonly<Record<string, number>> = { pass: 10, warn: 11, fail: 12 };
const code = (name: string): number => CODES[name] ?? -1;
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const [x = 0, y = 0] = line.split(' ').map(Number);
  let res: string;
  try {
    res = `${code(verdictName(x))} ${code(verdictName(y))}`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${x} ${y}] => ${res}`);
}
