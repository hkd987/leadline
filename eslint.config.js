// ESLint flat config. Layer import rules are generated from architecture.json,
// which is the single source of truth for the package layering.
import { readFileSync } from 'node:fs';
import { builtinModules } from 'node:module';
import js from '@eslint/js';
import tseslint from 'typescript-eslint';

const architecture = JSON.parse(readFileSync(new URL('./architecture.json', import.meta.url), 'utf8'));
const layers = Object.entries(architecture.layers);
const builtins = [...builtinModules.filter((m) => !m.startsWith('_')), ...builtinModules.map((m) => `node:${m}`)];

const escape = (s) => s.replace(/[.*+?^${}()|[\]\\/]/g, '\\$&');

/** no-restricted-imports options for one layer's source (or test) files. */
function restrictedImports(name, layer, { tests }) {
  const forbiddenPackages = layers
    .filter(([other]) => other !== name && !layer.mayImport.includes(other))
    .flatMap(([, l]) => l.packages);
  const patterns = [];
  if (forbiddenPackages.length > 0) {
    patterns.push({
      regex: `^(${forbiddenPackages.map(escape).join('|')})(/.*)?$`,
      message: `architecture.json: layer "${name}" may import only [${layer.mayImport.join(', ')}].`,
    });
  }
  if (!layer.thirdParty) {
    const allowed = ['\\.', '@leadline/', 'node:', ...(tests ? ['vitest', 'fast-check'] : [])];
    patterns.push({
      regex: `^(?!(${allowed.join('|')}))(?!(${builtinModules.map(escape).join('|')})$)`,
      message: `architecture.json: layer "${name}" may not import third-party libraries; put them behind a port in adapters.`,
    });
  }
  const paths = !layer.nodeBuiltins && !tests
    ? builtins.map((b) => ({ name: b, message: `architecture.json: layer "${name}" may not import Node built-ins; use a port.` }))
    : [];
  return ['error', { paths, patterns }];
}

const layerConfigs = layers.flatMap(([name, layer]) => [
  {
    files: [`packages/${name}/src/**/*.ts`],
    ignores: ['**/*.test.ts'],
    rules: { 'no-restricted-imports': restrictedImports(name, layer, { tests: false }) },
  },
  {
    files: [`packages/${name}/src/**/*.test.ts`, `packages/${name}/test/**/*.ts`],
    rules: { 'no-restricted-imports': restrictedImports(name, layer, { tests: true }) },
  },
]);

export default tseslint.config(
  { ignores: ['**/dist/**', '**/coverage/**', '**/node_modules/**', 'examples/**', 'plugin/**', '.leadline/**'] },
  js.configs.recommended,
  ...tseslint.configs.strictTypeChecked,
  ...tseslint.configs.stylisticTypeChecked,
  {
    languageOptions: {
      parserOptions: { projectService: true, tsconfigRootDir: import.meta.dirname },
    },
    linterOptions: { reportUnusedDisableDirectives: 'error' },
    rules: {
      '@typescript-eslint/no-floating-promises': 'error',
      '@typescript-eslint/no-misused-promises': 'error',
      '@typescript-eslint/switch-exhaustiveness-check': 'error',
      '@typescript-eslint/consistent-type-imports': 'error',
      '@typescript-eslint/no-import-type-side-effects': 'error',
      '@typescript-eslint/explicit-module-boundary-types': 'error',
      '@typescript-eslint/restrict-template-expressions': ['error', { allowNumber: true }],
      '@typescript-eslint/no-unused-vars': ['error', { argsIgnorePattern: '^_', varsIgnorePattern: '^_', ignoreRestSiblings: true }],
      eqeqeq: 'error',
      'no-console': 'error',
    },
  },
  // The core is deterministic, total and free of mutable classes (spec: Design rules).
  {
    files: ['packages/core/src/**/*.ts'],
    ignores: ['**/*.test.ts'],
    rules: {
      'no-restricted-globals': ['error', 'Date', 'process', 'globalThis', 'console', 'setTimeout', 'setInterval', 'fetch', 'Intl'],
      'no-restricted-properties': [
        'error',
        { object: 'Math', property: 'random', message: 'The core reads no randomness.' },
        { property: 'toLocaleString', message: 'The core reads no locale.' },
        { property: 'localeCompare', message: 'The core reads no locale.' },
      ],
      'no-restricted-syntax': [
        'error',
        { selector: 'ThrowStatement', message: 'The core returns results and does not throw.' },
        { selector: 'ClassDeclaration', message: 'Core code is plain functions; no classes.' },
        { selector: 'ClassExpression', message: 'Core code is plain functions; no classes.' },
        { selector: 'AwaitExpression', message: 'The core is synchronous.' },
        { selector: 'FunctionDeclaration[async=true]', message: 'The core is synchronous.' },
        { selector: 'ArrowFunctionExpression[async=true]', message: 'The core is synchronous.' },
      ],
    },
  },
  {
    files: ['**/*.test.ts', '**/test/**/*.ts'],
    rules: {
      '@typescript-eslint/no-non-null-assertion': 'error',
      '@typescript-eslint/explicit-module-boundary-types': 'off',
    },
  },
  ...layerConfigs,
  {
    files: ['**/*.js', '**/*.mjs'],
    extends: [tseslint.configs.disableTypeChecked],
    languageOptions: { globals: { URL: 'readonly', process: 'readonly', console: 'readonly' } },
  },
);
