// Steps for the slug, Assumes and quoting rules of features/core/rule-text.feature.
import assert from 'node:assert/strict';
import { Before, Given, Then, When } from '@cucumber/cucumber';
import { isRuleId, parseAssumes, slugify, unquotedRuleLines } from '../../packages/core/src/index.ts';

let slug: string | undefined;
let description = '';
let quoted: { text: string; assumes: string[] } | undefined;
let lines: string[] = [];

Before(() => {
  slug = undefined;
  description = '';
  quoted = undefined;
  lines = [];
});

When('the rule text {string} is slugged', (text: string) => {
  slug = slugify(text);
});
Then('the slug is {string}, a valid rule id', (expected: string) => {
  assert.equal(slug, expected);
  assert.ok(isRuleId(expected));
});

Given('the rule description:', (text: string) => {
  description = text;
});
Then('the Assumes lines are {string} and {string}', (a: string, b: string) => {
  assert.deepEqual(parseAssumes(description), [a, b]);
});

Given('a rule {string} that assumes {string}', (text: string, assumes: string) => {
  quoted = { text, assumes: [assumes] };
});
When('the text quotes only {string}', (line: string) => {
  lines = [line];
});
When('the text also quotes {string}', (line: string) => {
  lines.push(line);
});
Then('the unquoted rule lines are {string}', (expected: string) => {
  assert.ok(quoted);
  assert.deepEqual(unquotedRuleLines(lines.join('\n'), quoted), [expected]);
});
Then('no rule line is unquoted', () => {
  assert.ok(quoted);
  assert.deepEqual(unquotedRuleLines(lines.join('\n'), quoted), []);
});
