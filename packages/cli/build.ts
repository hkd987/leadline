// Bundles the CLI into one ESM file, dist/leadline.mjs, for npm, the GitHub Action and the plugin.
// The tree-sitter grammars and runtime are WebAssembly files, copied to dist/grammars/ beside it.
import { copyFileSync, mkdirSync, readdirSync, rmSync } from 'node:fs';
import { createRequire } from 'node:module';
import { fileURLToPath } from 'node:url';
import { build } from 'esbuild';

const here = (path: string): string => fileURLToPath(new URL(path, import.meta.url));
const dist = here('./dist/');
const grammars = here('../adapters/grammars/');

rmSync(dist, { recursive: true, force: true });
await build({
  entryPoints: [here('./src/bin.ts')],
  outfile: `${dist}leadline.mjs`,
  bundle: true,
  platform: 'node',
  format: 'esm',
  target: 'node22',
  sourcemap: 'linked',
  legalComments: 'linked',
  logLevel: 'warning',
});

mkdirSync(`${dist}grammars`, { recursive: true });
for (const file of readdirSync(grammars).filter((f) => f.endsWith('.wasm') || f.startsWith('LICENSE'))) {
  copyFileSync(`${grammars}${file}`, `${dist}grammars/${file}`);
}
const adapters = createRequire(here('../adapters/package.json'));
copyFileSync(adapters.resolve('web-tree-sitter/web-tree-sitter.wasm'), `${dist}grammars/web-tree-sitter.wasm`);
