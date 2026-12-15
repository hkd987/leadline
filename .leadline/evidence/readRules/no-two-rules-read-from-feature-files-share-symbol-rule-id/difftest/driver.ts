// Native driver for the native-run check: the unchanged readRules from
// packages/core/src/gherkin.ts, run by Node on every case of cases.txt. A case is a list of
// items separated by `|`: `F <tags>` starts a feature file with those feature-level tags,
// `R <tags> = <name>` adds a rule to it with the description "Assumes: the input is valid",
// `r <tags> = <name>` one with no description; `-` is no feature file. Rule k of the case (from
// 0, across the files) is on line k + 1.
//
// `node driver.ts cases.txt` prints `[case] => out=<k,...> dup=<n>`: the rules readRules returns,
// as the numbers k of the parsed rules they come from, and its number of duplicate-rule problems;
// `=> FAULT` if it throws.
//
// `node driver.ts --encode cases.txt` prints, for the encoding (Run.lean), each case, a tab, and
// `np`, `has`, `sym`, `rid`, `key` separated by tabs: what the live readRule gives for each parsed
// rule, taken from readRules on that parsed rule alone (with one rule there is no duplicate),
// strings as ids from 1 in order of first use. The repository root comes from LEADLINE_REPO
// (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

interface Tag {
  name: string;
  line: number;
}
interface Parsed {
  name: string;
  line: number;
  tags: Tag[];
  description: string;
  scenarios: never[];
}
interface Feature {
  file: string;
  tags: Tag[];
  rules: Parsed[];
}
interface ReadRule {
  symbol: string;
  ruleId: string;
  location: { file: string; line: number };
}

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { readRules, ruleKey } = (await import(resolve(root, 'packages/core/src/gherkin.ts'))) as {
  readRules: (features: readonly Feature[]) => { rules: readonly ReadRule[]; problems: readonly { code: string }[] };
  ruleKey: (rule: { symbol: string; ruleId: string }) => string;
};

const words = (s: string): string[] => s.split(' ').filter((w) => w.length > 0);

function features(line: string): Feature[] | null {
  if (line.trim() === '-') return [];
  const out: Feature[] = [];
  let k = 0;
  for (const item of line.split('|').map((s) => s.trim())) {
    const head = item.slice(0, 1);
    if (head === 'F') {
      out.push({ file: `f${out.length}.feature`, tags: words(item.slice(1)).map((name) => ({ name, line: 1 })), rules: [] });
    } else if (head === 'R' || head === 'r') {
      const feature = out[out.length - 1];
      const eq = item.indexOf('=');
      if (feature === undefined || eq < 0) return null;
      k += 1;
      const line = k;
      feature.rules.push({
        name: item.slice(eq + 1).trim(),
        line,
        tags: words(item.slice(1, eq)).map((name) => ({ name, line })),
        description: head === 'R' ? 'Assumes: the input is valid' : '',
        scenarios: [],
      });
    } else {
      return null;
    }
  }
  return out;
}

function encode(fs: readonly Feature[]): string {
  const ids = new Map<string, number>();
  const id = (s: string): number => {
    const known = ids.get(s);
    if (known !== undefined) return known;
    ids.set(s, ids.size + 1);
    return ids.size;
  };
  const has: number[] = [];
  const sym: number[] = [];
  const rid: number[] = [];
  const key: number[] = [];
  for (const f of fs) {
    for (const parsed of f.rules) {
      const [rule] = readRules([{ file: f.file, tags: f.tags, rules: [parsed] }]).rules;
      has.push(rule === undefined ? 0 : 1);
      sym.push(rule === undefined ? 0 : id(rule.symbol));
      rid.push(rule === undefined ? 0 : id(rule.ruleId));
      key.push(rule === undefined ? 0 : id(ruleKey(rule)));
    }
  }
  return [has.length, has.join(' '), sym.join(' '), rid.join(' '), key.join(' ')].join('\t');
}

const encodeMode = process.argv[2] === '--encode';
const path = (encodeMode ? process.argv[3] : process.argv[2]) ?? 'cases.txt';
for (const line of readFileSync(path, 'utf8').split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const fs = features(line);
  if (encodeMode) {
    console.log(fs === null ? `${line}\tBADCASE` : `${line}\t${encode(fs)}`);
    continue;
  }
  let res: string;
  if (fs === null) {
    res = 'BADCASE';
  } else {
    try {
      const read = readRules(fs);
      const out = read.rules.map((r) => r.location.line - 1);
      const dup = read.problems.filter((p) => p.code === 'duplicate-rule').length;
      res = `out=${out.join(',')} dup=${dup}`;
    } catch {
      res = 'FAULT';
    }
  }
  console.log(`[${line}] => ${res}`);
}
