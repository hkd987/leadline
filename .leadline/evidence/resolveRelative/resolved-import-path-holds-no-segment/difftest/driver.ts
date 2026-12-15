// Native driver for the native-run check: the unchanged resolveRelative from
// packages/core/src/lint.ts, run by Node on every case of cases.txt. A case is
// `nf f[0..nf) ns s[0..ns)`: the segments of fromFile and of the specifier, each a code
// as in Verify.lean (0 is '', 1 is '.', 2 is '..', k > 2 is `s<k>`, k < 0 is `n<-k>`),
// joined by '/'. It prints `[case] => "<result>"`, the returned path as JSON, or
// `=> FAULT` if the call throws. The repository root comes from LEADLINE_REPO (set by
// run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { resolveRelative } = (await import(resolve(root, 'packages/core/src/lint.ts'))) as {
  resolveRelative: (fromFile: string, specifier: string) => string;
};
const segment = (code: number): string =>
  code === 0 ? '' : code === 1 ? '.' : code === 2 ? '..' : code > 0 ? `s${code}` : `n${-code}`;
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line.split(' ').map(Number);
  const nf = xs[0] ?? 0;
  const f = xs.slice(1, 1 + nf);
  const ns = xs[1 + nf] ?? 0;
  const s = xs.slice(2 + nf, 2 + nf + ns);
  let res: string;
  try {
    res = JSON.stringify(resolveRelative(f.map(segment).join('/'), s.map(segment).join('/')));
  } catch {
    res = 'FAULT';
  }
  console.log(`[${xs.join(' ')}] => ${res}`);
}
