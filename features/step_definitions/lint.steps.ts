// Steps for features/core/lint.feature: impure tagged functions and exported ones without rules.
import assert from 'node:assert/strict';
import { Before, Given, Then, When } from '@cucumber/cucumber';
import type { DomainFunction, Problem, Rule } from '../../packages/core/src/index.ts';
import { adapterImport, lintFunctions, resolveRelative, unprovedExports } from '../../packages/core/src/index.ts';

let resolved: string | undefined;
let domain = '';
let rules: Rule[] = [];
let tagged: { symbol: string; isAsync: boolean; min: number } | undefined;
let problems: readonly Problem[] = [];
let functions: DomainFunction[] = [];
let proved = new Set<string>();

Before(() => {
  resolved = undefined;
  domain = '';
  rules = [];
  tagged = undefined;
  problems = [];
  functions = [];
  proved = new Set();
});

const rule = (symbol: string, ruleId: string): Rule => ({
  symbol,
  alsoProves: [],
  ruleId,
  pattern: 'bounds',
  text: ruleId,
  assumes: [],
  scenarios: [],
  location: { file: 'features/a.feature', line: 1 },
});
const inDomain = (path: string): boolean => path.startsWith(`${domain}/`);
const fn = (id: string, exported: boolean): DomainFunction => ({ id, file: id.split('#')[0] ?? '', line: 1, exported });

When('the import {string} is resolved from {string}', (specifier: string, file: string) => {
  resolved = resolveRelative(file, specifier);
});
Then('the resolved path is {string}', (expected: string) => {
  assert.equal(resolved, expected);
});

Given('the domain is the folder {string}', (folder: string) => {
  domain = folder;
});
Then('the import {string} from {string} is not flagged', (specifier: string, file: string) => {
  assert.equal(adapterImport('typescript', file, specifier, inDomain), undefined);
});
Then('the import {string} from {string} is flagged', (specifier: string, file: string) => {
  assert.notEqual(adapterImport('typescript', file, specifier, inDomain), undefined);
});

Given('the tagged function {string} is async and has {int} rule, with at least {int} asked for', (symbol: string, n: number, min: number) => {
  tagged = { symbol, isAsync: true, min };
  rules = Array.from({ length: n }, (_, i) => rule(symbol, `rule-${i}`));
});
When('lint checks it', () => {
  assert.ok(tagged);
  const facts = { id: `src/domain/fee.ts#${tagged.symbol}`, language: 'typescript' as const, file: 'src/domain/fee.ts', line: 1 };
  problems = lintFunctions({
    rules,
    functions: new Map([[tagged.symbol, { ...facts, isAsync: tagged.isAsync, nondeterminism: [], imports: [] }]]),
    minRulesPerFunction: tagged.min,
    inDomain,
  });
});
Then('lint warns {string} and {string}', (a: string, b: string) => {
  assert.deepEqual(problems.map((p) => p.code), [a, b]);
});

Given('the exported functions {string} and {string}, and the private function {string}', (a: string, b: string, c: string) => {
  functions = [fn(a, true), fn(b, true), fn(c, false)];
});
Given('a rule proves {string}', (id: string) => {
  proved.add(id);
});
Then('with the scope {string} only {string} is reported', (scope: string, id: string) => {
  assert.deepEqual(unprovedExports(scope === 'exported' ? 'exported' : 'tagged', 'advisory', functions, proved).map((p) => p.location?.file), [id.split('#')[0]]);
  assert.match(unprovedExports('exported', 'advisory', functions, proved)[0]?.message ?? '', new RegExp(`^${id}`, 'u'));
});
Then('with the scope {string} nothing is reported', (scope: string) => {
  assert.deepEqual(unprovedExports(scope === 'exported' ? 'exported' : 'tagged', 'enforced', functions, proved), []);
});
