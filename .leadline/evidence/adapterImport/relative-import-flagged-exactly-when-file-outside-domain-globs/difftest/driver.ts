// Native driver for the native-run check: the unchanged adapterImport from
// packages/core/src/lint.ts, run by Node on every case of cases.txt. A case is
// `lang first io ans v w` (codes as in Verify.lean): the specifier is entry v of the
// table below for (lang, first, io), the file entry w of the files for lang, and
// inDomain answers ans (1 yes, 0 no) and counts its calls. It prints
// `[case] => <result> <calls>`, the result as 0 (undefined), 1 (outside the domain
// globs), 2 (an I/O module) or 9 (anything else), `=> MISMATCH` if the specifier's
// first code unit is not `first`, or `=> FAULT` if the call throws. The repository
// root comes from LEADLINE_REPO (set by run.sh).
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = process.env['LEADLINE_REPO'] ?? process.cwd();
const { adapterImport } = (await import(resolve(root, 'packages/core/src/lint.ts'))) as {
  adapterImport: (language: string, file: string, specifier: string, inDomain: (path: string) => boolean) => string | undefined;
};
const LANGUAGES = ['typescript', 'python', 'java', 'go'];
const FILES: Record<number, string[]> = {
  0: ['src/domain/fee.ts', 'src/domain/a/fee.ts', 'lib/x.ts'],
  1: ['src/domain/fee.py', 'pkg/domain/sub/fee.py'],
  2: ['Fee.java', 'src/main/java/Fee.java'],
  3: ['fee.go'],
};
/** Specifiers by `lang first io`. */
const SPECIFIERS: Record<string, string[]> = {
  '0 46 0': ['./money', '../adapters/db', './tiers.ts', '.', '..', '../../x/./y.js', './a/b.mjs'],
  '0 46 1': ['./money', '../adapters/db'],
  '0 110 1': ['node:fs', 'net'],
  '0 110 0': ['nanoid'],
  '0 100 1': ['dns', 'dgram'],
  '0 100 0': ['decimal.js'],
  '0 64 1': ['@aws-sdk/client-s3', '@prisma/client'],
  '0 64 0': ['@scope/pure'],
  '0 112 1': ['pg', 'process'],
  '0 112 0': ['pure-lib'],
  '0 -1 0': [''],
  '1 46 0': ['.tiers', '..adapters.db', '.', '...x.y'],
  '1 46 1': ['.tiers'],
  '1 111 1': ['os', 'os.path'],
  '1 111 0': ['operator'],
  '1 100 0': ['decimal', 'dataclasses'],
  '1 114 1': ['requests', 'random'],
  '1 114 0': ['re'],
  '1 -1 0': [''],
  '2 106 1': ['java.io.File', 'java.time.Clock', 'java.util.Random'],
  '2 106 0': ['java.math.BigDecimal', 'java.util.List'],
  '2 111 1': ['org.springframework.web.Bind'],
  '2 111 0': ['org.example.Fee'],
  '2 -1 0': [''],
  '2 46 0': ['.x', '..y'],
  '3 46 0': ['./x'],
  '3 102 0': ['fmt'],
};
const text = readFileSync(process.argv[2] ?? 'cases.txt', 'utf8');
for (const line of text.split('\n').filter((l) => l.length > 0 && !l.startsWith('#'))) {
  const xs = line.split(' ').map(Number);
  const [lang, first, io, ans, v, w] = xs as [number, number, number, number, number, number];
  const specifier = SPECIFIERS[`${lang} ${first} ${io}`]?.[v] ?? '?';
  const file = FILES[lang]?.[w] ?? '?';
  let res: string;
  if ((specifier.length === 0 ? -1 : specifier.charCodeAt(0)) !== first) {
    res = 'MISMATCH';
  } else {
    let calls = 0;
    try {
      const why = adapterImport(LANGUAGES[lang] ?? '?', file, specifier, () => {
        calls += 1;
        return ans === 1;
      });
      const code = why === undefined ? 0
        : why === `imports ${specifier}, which is outside the domain globs` ? 1
        : why === `imports ${specifier}, an I/O module` ? 2 : 9;
      res = `${code} ${calls}`;
    } catch {
      res = 'FAULT';
    }
  }
  console.log(`[${xs.join(' ')}] => ${res}`);
}
