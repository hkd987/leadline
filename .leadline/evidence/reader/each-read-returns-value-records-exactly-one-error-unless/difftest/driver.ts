// Native driver for the native-run check: the unchanged reader from
// packages/core/src/json.ts, run by Node on every case of cases.txt. A case is
// `m fk v nonEmpty isInt isFinite atLeast strList member ne` (codes as in Verify.lean).
// It builds an object whose field `key` holds a value of kind fk that passes exactly
// the tests the flags say (fk -1: no such key; fk 6: the key holds undefined), records
// ne earlier errors, makes read m, and prints `[case] => res ne`: res is v when the read
// returns the field's own value, -1 when it returns undefined, -999 otherwise; ne is the
// number of errors after the read. It prints `=> FAULT` if the read throws. The
// repository root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

interface Reader {
  readonly errors: string[];
  string(key: string): unknown;
  optionalString(key: string): unknown;
  oneOf(key: string, allowed: readonly unknown[]): unknown;
  integer(key: string, min: number): unknown;
  optionalNumber(key: string, min: number): unknown;
  object(key: string): unknown;
  optionalObject(key: string): unknown;
  stringArray(key: string): unknown;
}
const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const core = (await import(resolve(root, 'packages/core/src/json.ts'))) as {
  reader: (value: Record<string, unknown>, at: string) => Reader;
};
const KEYS = ['k', 'name', '', '0', 'a.b', 'length'];
const AT = ['', 'entry', 'a.b'];
const ARRAYS = ['[]', '[""]', '[1]', '["a",2]'];
const OBJECTS = ['{}', '{"a":1}', '{"length":0}', '{"0":"x"}'];

/** The field's value and the `min` a number read is given. */
function field(fk: number, v: number, f: Record<string, number>): { value: unknown; min: number } {
  switch (fk) {
    case 0: return { value: null, min: 0 };
    case 1: return { value: v % 2 === 0, min: 0 };
    case 2:
      if (f['isFinite'] === 0) {
        return { value: f['atLeast'] === 1 ? Infinity : v % 2 === 0 ? -Infinity : NaN, min: 0 };
      }
      return { value: f['isInt'] === 1 ? v : v + 0.5, min: f['atLeast'] === 1 ? v : v + 1 };
    case 3: return { value: f['nonEmpty'] === 1 ? `s${v}` : '', min: 0 };
    case 4: return { value: f['strList'] === 1 ? ['a', 'b'] : JSON.parse(ARRAYS[v % 4] ?? '[]'), min: 0 };
    case 5: return { value: JSON.parse(OBJECTS[v % 4] ?? '{}'), min: 0 };
    default: return { value: undefined, min: 0 };
  }
}

const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line.split(' ').map(Number);
  const [m, fk, v, nonEmpty, isInt, isFinite, atLeast, strList, member, ne] = xs as [
    number, number, number, number, number, number, number, number, number, number,
  ];
  const flags = { nonEmpty, isInt, isFinite, atLeast, strList, member };
  const key = KEYS[(v + 1) % KEYS.length] ?? 'k';
  const { value, min } = field(fk, v, flags);
  // A parsed JSON object, then the field: absent (fk -1) or set (fk 6 holds undefined).
  const object = JSON.parse('{"other": 1}') as Record<string, unknown>;
  if (fk !== -1) object[key] = value;
  const allowed: unknown[] = member === 1 ? ['x-other', value] : ['x-other', 'y-other'];
  let res: string;
  try {
    const r = core.reader(object, AT[(v + 1) % AT.length] ?? '');
    for (let i = 0; i < ne; i++) r.errors.push('earlier: error');
    const reads = [
      () => r.string(key), () => r.optionalString(key), () => r.oneOf(key, allowed),
      () => r.integer(key, min), () => r.optionalNumber(key, min), () => r.object(key),
      () => r.optionalObject(key), () => r.stringArray(key),
    ];
    const read = reads[m];
    if (read === undefined) throw new Error(`no read ${m}`);
    const out = read();
    const code = out === undefined ? -1 : fk !== -1 && Object.is(out, object[key]) ? v : -999;
    res = `${code} ${r.errors.length}`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${xs.join(' ')}] => ${res}`);
}
