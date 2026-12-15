// Steps for features/core/rules.feature: reading, keying and hashing rules.
import assert from 'node:assert/strict';
import { Before, Given, Then, When } from '@cucumber/cucumber';
import type { ParsedFeature, Pattern, Rule, RuleSet } from '../../packages/core/src/index.ts';
import { readRules, ruleHashInput, ruleKey } from '../../packages/core/src/index.ts';

let features: ParsedFeature[] = [];
let read: RuleSet | undefined;
let key: string | undefined;
let rule: Rule | undefined;
let hashInput: string | undefined;

Before(() => {
  features = [];
  read = undefined;
  key = undefined;
  rule = undefined;
  hashInput = undefined;
});

Given('two feature files that both hold the rule {string} tagged {string}', (text: string, tags: string) => {
  features = ['features/a.feature', 'features/b.feature'].map((file) => ({
    file,
    tags: [],
    rules: [{ name: text, line: 3, tags: tags.split(' ').map((name) => ({ name, line: 2 })), description: 'Assumes: nothing', scenarios: [] }],
  }));
});
When('Leadline reads their rules', () => {
  read = readRules(features);
});
Then('it reads {int} rule and reports the error {string}', (n: number, code: string) => {
  assert.equal(read?.rules.length, n);
  assert.deepEqual(read.problems.map((p) => p.code), [code]);
});

When('the key for {string} and {string} is made', (symbol: string, ruleId: string) => {
  key = ruleKey({ symbol, ruleId });
});
Then('the key is {string}', (expected: string) => {
  assert.equal(key, expected);
});

Given('the rule {string} proving {string} with the pattern {string}', (text: string, symbol: string, pattern: string) => {
  rule = {
    symbol,
    alsoProves: [],
    ruleId: 'rule',
    pattern: pattern as Pattern,
    text,
    assumes: [],
    scenarios: [],
    location: { file: 'features/a.feature', line: 3 },
  };
  hashInput = ruleHashInput(rule);
});
When('its text becomes {string}', (text: string) => {
  assert.ok(rule);
  rule = { ...rule, text };
});
Then('its hash input changes', () => {
  assert.ok(rule);
  assert.notEqual(ruleHashInput(rule), hashInput);
});
