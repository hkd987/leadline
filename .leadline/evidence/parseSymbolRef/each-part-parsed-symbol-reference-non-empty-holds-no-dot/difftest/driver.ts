// Native driver for the native-run check: the unchanged parseSymbolRef from
// packages/core/src/symbols.ts, run by Node on every case of cases.txt. Each case
// gives the text as UTF-16 code units (the oracle after ';' is for the encoding
// only). It prints `[case] => ok` and the code units of each part of the path,
// `=> err match` when the text is not of the form name(signature), `=> err parts`
// when a part is not an identifier, or `=> FAULT` if the call throws. The
// repository root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

interface SymbolRef {
  readonly path: readonly string[];
  readonly signature?: readonly string[];
}
type Result<T, E> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly error: E };

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const core = (await import(resolve(root, 'packages/core/src/symbols.ts'))) as {
  parseSymbolRef: (text: string) => Result<SymbolRef, string>;
};
const units = (s: string): string => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i)).join(',');
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const [left = ''] = line.split(';');
  const codes = left.trim().split(' ').filter((s) => s.length > 0).map(Number);
  let res: string;
  try {
    const r = core.parseSymbolRef(String.fromCharCode(...codes));
    if (r.ok) {
      res = `ok ${r.value.path.map(units).join(' / ')}`;
    } else {
      res = r.error.includes('expected name') ? 'err match' : 'err parts';
    }
  } catch {
    res = 'FAULT';
  }
  console.log(`[${line}] => ${res}`);
}
