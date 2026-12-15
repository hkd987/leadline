// Native driver for the native-run check: the unchanged isObject from
// packages/core/src/json.ts, run by Node on every case of cases.txt. A case is
// `kind n`: kind as in Verify.lean (null 0, boolean 1, number 2, string 3, array 4,
// object 5; outside pre: undefined 6, a function 7, a symbol 8, a bigint 9), and n picks
// one of eight values of that kind (arrays and objects come from JSON.parse). It prints
// `[case] => 1` for true, `=> 0` for false, or `=> FAULT` if the call throws. The
// repository root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const core = (await import(resolve(root, 'packages/core/src/json.ts'))) as {
  isObject: (value: unknown) => boolean;
};
const NUMBERS = [0, -0, 1, -1, 1.5, 1e308, -1e-7, 42];
const STRINGS = ['', 'a', 'text', '{}', 'null', '[]', ' ', 'é'];
const ARRAYS = ['[]', '[1]', '[null]', '[[]]', '[{}]', '["a","b"]', '[1,2,3]', '[{"a":1}]'];
const OBJECTS = ['{}', '{"a":1}', '{"length":0}', '{"0":"x"}', '{"__proto__":{}}', '{"a":null}', '{"constructor":1}', '{"b":[1]}'];
function valueOf(kind: number, n: number): unknown {
  const i = n % 8;
  switch (kind) {
    case 0: return null;
    case 1: return i % 2 === 0;
    case 2: return NUMBERS[i];
    case 3: return STRINGS[i];
    case 4: return JSON.parse(ARRAYS[i] ?? '[]') as unknown;
    case 5: return JSON.parse(OBJECTS[i] ?? '{}') as unknown;
    case 6: return undefined;
    case 7: return () => n;
    case 8: return Symbol(String(n));
    default: return BigInt(n);
  }
}
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line.split(' ').map(Number);
  const [kind, n] = xs as [number, number];
  let res: string;
  try {
    const r = core.isObject(valueOf(kind, n));
    res = r === true ? '1' : r === false ? '0' : 'NOT A BOOLEAN';
  } catch {
    res = 'FAULT';
  }
  console.log(`[${xs.join(' ')}] => ${res}`);
}
