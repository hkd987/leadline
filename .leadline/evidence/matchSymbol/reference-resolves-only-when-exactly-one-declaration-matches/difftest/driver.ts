// Native driver for the native-run check: the unchanged matchSymbol from
// packages/core/src/symbols.ts, run by Node on every case of cases.txt. Each case
// is a list of integers: the declarations (path and parameter types as string
// codes) and the reference (path, and a signature or none); see cases.txt. It
// prints `[case] => kind res`: kind 1 and the index of the resolved declaration
// for `ok`, kind 0 for `none` and 2 for `ambiguous` (res -1), or `=> FAULT` if
// the call throws. The repository root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

interface Declaration {
  readonly id: string;
  readonly qualifiedPath: readonly string[];
  readonly parameterTypes: readonly string[];
}
type Res<T, E> = { ok: true; value: T } | { ok: false; error: E };
const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const core = (await import(resolve(root, 'packages/core/src/symbols.ts'))) as {
  matchSymbol: (
    ref: { path: readonly string[]; signature?: readonly string[] },
    declarations: readonly Declaration[],
  ) => Res<Declaration, { kind: string }>;
};
const WORDS = ['', 'Fees', 'lateFee', 'int', 'fee', 'Map', 'a.b', 'x'];
const word = (c: number): string => WORDS[c] ?? `s${c}`;
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line.split(' ').map(Number);
  let at = 0;
  const next = (): number => xs[at++] ?? 0;
  const take = (): string[] => {
    const n = next();
    return Array.from({ length: n }, () => word(next()));
  };
  const nd = next();
  const declarations: Declaration[] = [];
  for (let d = 0; d < nd; d++) {
    const qualifiedPath = take();
    const parameterTypes = take();
    declarations.push({ id: `d${d}`, qualifiedPath, parameterTypes });
  }
  const path = take();
  const hasSig = next();
  const sig = take();
  const ref = hasSig === 1 ? { path, signature: sig } : { path };
  let res: string;
  try {
    const r = core.matchSymbol(ref, declarations);
    res = r.ok ? `1 ${declarations.indexOf(r.value)}` : r.error.kind === 'none' ? '0 -1' : r.error.kind === 'ambiguous' ? '2 -1' : 'UNKNOWN';
  } catch {
    res = 'FAULT';
  }
  console.log(`[${line}] => ${res}`);
}
