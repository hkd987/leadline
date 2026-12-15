// Native driver for the native-run check: the unchanged encodeConfig and decodeConfig
// from packages/core/src/config.ts, run by Node on every case of cases.txt. A case is
// the 17 values of configNames in Verify.lean, then the strings of the array s. A string
// n is "" for 0, the n-th of MODES ++ SCOPES for 1 to 4, and `s<n>` above; a list is the
// slice s[lo..hi); a language is present when its flag is 1. It prints `[case] => err`,
// or `=> ok` and the decoded config: schemaVersion, the features, each language's globs
// in the order of LANGUAGES (`_` when absent), the commit, the mode,
// minRulesPerFunction, the scope and budgetMinutesPerRule, a list as its strings joined
// by commas; or `=> FAULT` if a call throws. The repository root comes from LEADLINE_REPO.
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

type Rec = Record<string, unknown>;
const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const model = (await import(resolve(root, 'packages/core/src/model.ts'))) as Record<string, readonly string[]>;
const core = (await import(resolve(root, 'packages/core/src/config.ts'))) as {
  encodeConfig: (config: unknown) => unknown;
  decodeConfig: (value: unknown) => { ok: true; value: Rec } | { ok: false };
};
const ENUMS = [...(model['MODES'] ?? []), ...(model['SCOPES'] ?? [])];
const LANGUAGES = model['LANGUAGES'] ?? [];
const str = (n: number): string => (n === 0 ? '' : n <= 4 ? (ENUMS[n - 1] ?? '') : `s${n}`);
const code = (s: unknown): string =>
  s === '' ? '0' : ENUMS.includes(s as string) ? String(ENUMS.indexOf(s as string) + 1) : String(s).slice(1);
const list = (v: unknown): string => (v as unknown[]).map(code).join(',');

const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line.split(' ').map(Number);
  const [sv, flo, fhi, ts, tsLo, tsHi, java, javaLo, javaHi, py, pyLo, pyHi, commit, mode, min, scope, budget] =
    xs as number[] as [number, number, number, number, number, number, number, number, number, number, number, number,
      number, number, number, number, number];
  const s = xs.slice(17).map(str);
  const slots: [number, number, number][] = [[ts, tsLo, tsHi], [java, javaLo, javaHi], [py, pyLo, pyHi]];
  const domain: Rec = {};
  LANGUAGES.forEach((language, i) => {
    const [flag, lo, hi] = slots[i] ?? [0, 0, 0];
    if (flag === 1) {
      domain[language] = s.slice(lo, hi);
    }
  });
  const config = {
    schemaVersion: sv,
    features: s.slice(flo, fhi),
    domain,
    codeProof: { commit: str(commit) },
    policy: { mode: str(mode), minRulesPerFunction: min, scope: str(scope) },
    budgetMinutesPerRule: budget,
  };
  let out: string;
  try {
    const r = core.decodeConfig(core.encodeConfig(config));
    if (!r.ok) {
      out = 'err';
    } else {
      const d = r.value;
      const dom = d['domain'] as Rec;
      const cp = d['codeProof'] as Rec;
      const p = d['policy'] as Rec;
      out = ['ok', String(d['schemaVersion']), list(d['features']),
        ...LANGUAGES.map((language) => (language in dom ? list(dom[language]) : '_')),
        code(cp['commit']), code(p['mode']), String(p['minRulesPerFunction']), code(p['scope']),
        String(d['budgetMinutesPerRule'])].join(' ');
    }
  } catch {
    out = 'FAULT';
  }
  console.log(`[${xs.join(' ')}] => ${out}`);
}
