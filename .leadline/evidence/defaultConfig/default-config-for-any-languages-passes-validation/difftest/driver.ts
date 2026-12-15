// Native driver for the native-run check: the unchanged defaultConfig, encodeConfig and
// decodeConfig from packages/core/src/config.ts, run by Node on every case of cases.txt. A
// case is the commit, then the languages. A string n is "" for 0, the n-th of MODES ++ SCOPES
// for 1 to 4, the n-th of the four literals of defaultConfig (LITERALS below) for 5 to 8, and
// `s<n>` above; a language n is the n-th of LANGUAGES for 1 to 3, "" for 0 and `l<n>` above.
// It prints `[case] => err`, or `=> ok` and the decoded config: schemaVersion, the features,
// each language's globs in the order of LANGUAGES (`_` when absent), the commit, the mode,
// minRulesPerFunction, the scope and budgetMinutesPerRule, a list as its strings joined by
// commas; or `=> FAULT` if a call throws. The repository root comes from LEADLINE_REPO.
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

type Rec = Record<string, unknown>;
const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const model = (await import(resolve(root, 'packages/core/src/model.ts'))) as Record<string, readonly string[]>;
const core = (await import(resolve(root, 'packages/core/src/config.ts'))) as {
  defaultConfig: (languages: readonly string[], codeProofCommit: string) => unknown;
  encodeConfig: (config: unknown) => unknown;
  decodeConfig: (value: unknown) => { ok: true; value: Rec } | { ok: false };
};
const LITERALS = ['features/**/*.feature', 'src/domain/**/*.ts', 'src/main/java/**/domain/**/*.java', 'src/**/domain/**/*.py'];
const STRINGS = [...(model['MODES'] ?? []), ...(model['SCOPES'] ?? []), ...LITERALS];
const LANGUAGES = model['LANGUAGES'] ?? [];
const str = (n: number): string => (n === 0 ? '' : n <= 8 ? (STRINGS[n - 1] ?? '') : `s${n}`);
const lang = (n: number): string => (n === 0 ? '' : n <= 3 ? (LANGUAGES[n - 1] ?? '') : `l${n}`);
const code = (s: unknown): string =>
  s === '' ? '0' : STRINGS.includes(s as string) ? String(STRINGS.indexOf(s as string) + 1) : String(s).slice(1);
const list = (v: unknown): string => (v as unknown[]).map(code).join(',');

const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line.split(' ').map(Number);
  const [commit, ...languages] = xs as [number, ...number[]];
  let out: string;
  try {
    const r = core.decodeConfig(core.encodeConfig(core.defaultConfig(languages.map(lang), str(commit))));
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
