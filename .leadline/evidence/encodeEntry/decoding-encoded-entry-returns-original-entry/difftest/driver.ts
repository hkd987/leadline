// Native driver for the native-run check: the unchanged encodeEntry and decodeEntry
// from packages/core/src/entry.ts, run by Node on every case of cases.txt. A case is
// the 24 values of entryNames in Verify.lean: a string n is "" for 0, the n-th of
// LANGUAGES ++ PATTERNS ++ RESULTS ++ LANES for 1 to 14, and `s<n>` above; a
// duration n is n/4 for n >= 0 and (n+1)/4 below -1; -1 is undefined (an absent
// key). It prints `[case] => err`, or `=> ok` and the decoded entry's 24 values in
// the same codes, `_` for the fields of an absent counterexample or signOff, or
// `=> FAULT` if a call throws. The repository root comes from LEADLINE_REPO.
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

type Rec = Record<string, unknown>;
const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const model = (await import(resolve(root, 'packages/core/src/model.ts'))) as Record<string, readonly string[]>;
const core = (await import(resolve(root, 'packages/core/src/entry.ts'))) as {
  encodeEntry: (entry: unknown) => unknown;
  decodeEntry: (value: unknown) => { ok: true; value: Rec } | { ok: false };
};
const ENUMS = [model['LANGUAGES'], model['PATTERNS'], model['RESULTS'], model['LANES']].flatMap((l) => [...(l ?? [])]);
const str = (n: number): string | undefined => (n === -1 ? undefined : n === 0 ? '' : n <= 14 ? ENUMS[n - 1] : `s${n}`);
const num = (n: number): number | undefined => (n === -1 ? undefined : n >= 0 ? n / 4 : (n + 1) / 4);
const strCode = (s: unknown): string =>
  s === undefined ? '-1' : s === '' ? '0' : ENUMS.includes(s as string) ? String(ENUMS.indexOf(s as string) + 1) : String(s).slice(1);
const numCode = (x: unknown): string => (x === undefined ? '-1' : (x as number) >= 0 ? String((x as number) * 4) : String((x as number) * 4 - 1));
const opt = <T>(key: string, v: T | undefined): Rec => (v === undefined ? {} : { [key]: v });

const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line.split(' ').map(Number);
  const [sv, sym, lang, file, rid, rule, pat, sh, rh, res, outc, cx, cxIn, cxReg, lane, thm, cpc, ltc, evp, rat, dur, so, rev, note] =
    xs as number[] as [number, number, number, number, number, number, number, number, number, number, number, number,
      number, number, number, number, number, number, number, number, number, number, number, number];
  const entry = {
    schemaVersion: sv === -1 ? undefined : sv,
    symbol: str(sym), language: str(lang), file: str(file), ruleId: str(rid), rule: str(rule), pattern: str(pat),
    sourceHash: str(sh), ruleHash: str(rh), result: str(res), outcome: str(outc),
    ...(cx === 1 ? { counterexample: { inputs: str(cxIn), ...opt('regressionTest', str(cxReg)) } } : {}),
    lane: str(lane), ...opt('theorem', str(thm)),
    codeProofCommit: str(cpc), leanToolchain: str(ltc), evidencePath: str(evp), recordedAt: str(rat),
    ...opt('durationSeconds', num(dur)),
    ...(so === 1 ? { signOff: { reviewer: str(rev), ...opt('note', str(note)) } } : {}),
  };
  let out: string;
  try {
    const r = core.decodeEntry(core.encodeEntry(entry));
    if (!r.ok) {
      out = 'err';
    } else {
      const d = r.value;
      const c = d['counterexample'] as Rec | undefined;
      const s = d['signOff'] as Rec | undefined;
      out = ['ok', String(d['schemaVersion']), ...['symbol', 'language', 'file', 'ruleId', 'rule', 'pattern', 'sourceHash',
        'ruleHash', 'result', 'outcome'].map((k) => strCode(d[k])),
        c === undefined ? '-1' : '1', c === undefined ? '_' : strCode(c['inputs']), c === undefined ? '_' : strCode(c['regressionTest']),
        strCode(d['lane']), strCode(d['theorem']),
        ...['codeProofCommit', 'leanToolchain', 'evidencePath', 'recordedAt'].map((k) => strCode(d[k])),
        numCode(d['durationSeconds']),
        s === undefined ? '-1' : '1', s === undefined ? '_' : strCode(s['reviewer']), s === undefined ? '_' : strCode(s['note'])].join(' ');
    }
  } catch {
    out = 'FAULT';
  }
  console.log(`[${xs.join(' ')}] => ${out}`);
}
