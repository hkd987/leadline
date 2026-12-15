// Native driver for the native-run check: the unchanged lintFunctions from
// packages/core/src/lint.ts, run by Node on every case of cases.txt. A case is
// `min R rs[0..R) nap[0..R) aps[0..A) F fid[0..F) isAsync[0..F) nnd[0..F) nim[0..F) ans[0..NA)`
// (A and NA are the sums of nap and nim; codes as in Verify.lean). A name n is the
// symbol `s<n>`; rule r's alsoProves are the next nap[r] entries of aps; function i is
// the facts for `s<fid[i]>`: async when isAsync is 1 (2 leaves it undefined), with
// nnd[i] reads of Date.now and nim[i] imports, the next entries of ans: 1 is an
// import adapterImport flags (`node:fs` or `./out/x`), 0 one it does not (`lodash` or
// `./in/x`), alternating, with inDomain true exactly for paths without `out`. It prints
// `[case] => [n:c,...]`: for each name the rules mention, in increasing order, how many
// warnings begin with its symbol, or `=> FAULT` if the call throws. The repository
// root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

interface Problem { readonly message: string }
const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { lintFunctions } = (await import(resolve(root, 'packages/core/src/lint.ts'))) as {
  lintFunctions: (input: unknown) => readonly Problem[];
};
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line.split(' ').map(Number);
  let at = 0;
  const take = (n: number): number[] => { const out = xs.slice(at, at + n); at += n; return out; };
  const [min] = take(1) as [number];
  const [nr] = take(1) as [number];
  const rs = take(nr);
  const nap = take(nr);
  const aps = take(nap.reduce((a, b) => a + b, 0));
  const [nf] = take(1) as [number];
  const fid = take(nf);
  const isAsync = take(nf);
  const nnd = take(nf);
  const nim = take(nf);
  const ans = take(nim.reduce((a, b) => a + b, 0));
  let ap = 0;
  const rules = rs.map((s, r) => ({ symbol: `s${s}`, alsoProves: aps.slice(ap, (ap += nap[r] ?? 0)).map((a) => `s${a}`) }));
  let ip = 0;
  const functions = new Map(fid.map((f, i) => {
    const imports = ans.slice(ip, (ip += nim[i] ?? 0)).map((a, t) =>
      a === 1 ? (t % 2 === 0 ? 'node:fs' : './out/x') : (t % 2 === 0 ? 'lodash' : './in/x'));
    return [`s${f}`, {
      id: `s${f}`, language: 'typescript', file: 'src/f.ts', line: 1,
      isAsync: isAsync[i] === 2 ? undefined : isAsync[i] === 1,
      nondeterminism: Array.from({ length: nnd[i] ?? 0 }, () => 'Date.now'), imports,
    }];
  }));
  const names = [...new Set([...rs, ...aps])].sort((a, b) => a - b);
  let res: string;
  try {
    const problems = lintFunctions({ rules, functions, minRulesPerFunction: min, inDomain: (p: string) => !p.includes('out') });
    const count = (n: number): number => problems.filter((p) => p.message.split(': ', 1)[0] === `s${n}`).length;
    res = `[${names.map((n) => `${n}:${count(n)}`).join(',')}]`;
  } catch {
    res = 'FAULT';
  }
  console.log(`[${xs.join(' ')}] => ${res}`);
}
