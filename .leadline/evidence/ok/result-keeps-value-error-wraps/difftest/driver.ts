// Native driver for the native-run check: the unchanged ok and err from
// packages/core/src/result.ts, run by Node on every case of cases.txt. A case is
// `value error`, each an index into POOL (any other integer is a fresh object); it
// prints `[case] => a.ok a.hasValue a.value a.hasError b.ok b.hasError b.error b.hasValue`
// (codes as in Verify.lean: a field holding the very value passed prints that value's
// integer, anything else -999), or `=> FAULT` if a call throws. The repository root
// comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const core = (await import(resolve(root, 'packages/core/src/result.ts'))) as {
  ok: (value: unknown) => Record<string, unknown>;
  err: (error: unknown) => Record<string, unknown>;
};
const POOL: unknown[] = [
  undefined, null, 0, -0, 1, -1, 1.5, NaN, Infinity, '', 'text', true, false, {}, [], { a: 1 },
  () => 0, Symbol('s'),
];
const own = (o: object, key: string): number => (Object.prototype.hasOwnProperty.call(o, key) ? 1 : 0);
const flag = (b: unknown): string => (b === true ? '1' : b === false ? '0' : '-1');
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line.split(' ').map(Number);
  const [v, e] = xs as [number, number];
  const fresh = new Map<number, object>();
  const valueOf = (n: number): unknown => {
    if (n >= 0 && n < POOL.length) return POOL[n];
    if (!fresh.has(n)) fresh.set(n, { n });
    return fresh.get(n);
  };
  const value = valueOf(v);
  const error = valueOf(e);
  let res: string;
  try {
    const a = core.ok(value);
    const b = core.err(error);
    res = [
      flag(a['ok']), own(a, 'value'), Object.is(a['value'], value) ? v : -999, own(a, 'error'),
      flag(b['ok']), own(b, 'error'), Object.is(b['error'], error) ? e : -999, own(b, 'value'),
    ].join(' ');
  } catch {
    res = 'FAULT';
  }
  console.log(`[${xs.join(' ')}] => ${res}`);
}
