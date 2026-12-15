// Bundles the CLI into one ESM file, dist/leadline.mjs, for npm, the GitHub Action and the plugin.
import { build } from 'esbuild';

await build({
  entryPoints: [new URL('./src/bin.ts', import.meta.url).pathname],
  outfile: new URL('./dist/leadline.mjs', import.meta.url).pathname,
  bundle: true,
  platform: 'node',
  format: 'esm',
  target: 'node22',
  sourcemap: 'linked',
  legalComments: 'linked',
  logLevel: 'warning',
});
