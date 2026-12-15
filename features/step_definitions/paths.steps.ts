// Steps for features/core/paths.feature: evidence paths and Breeze run names.
import assert from 'node:assert/strict';
import { Before, Then, When } from '@cucumber/cucumber';
import { evidencePath, parseRunName, runName, symbolDir } from '../../packages/core/src/index.ts';

let made: string | undefined;
let parsed: ReturnType<typeof parseRunName>;

Before(() => {
  made = undefined;
  parsed = undefined;
});

When('the symbol {string} becomes a folder name', (symbol: string) => {
  made = symbolDir(symbol);
});
Then('the folder name is {string}', (expected: string) => {
  assert.equal(made, expected);
});
When('the evidence path for {string} and {string} is made', (symbol: string, ruleId: string) => {
  made = evidencePath(symbol, ruleId);
});
Then('the evidence path is {string}', (expected: string) => {
  assert.equal(made, expected);
});
When('the run name for {string} and {string} is parsed', (symbol: string, ruleId: string) => {
  parsed = parseRunName(runName(symbol, ruleId));
});
Then('the symbol folder is {string} and the rule id is {string}', (folder: string, ruleId: string) => {
  assert.deepEqual(parsed, { symbolDir: folder, ruleId });
});
