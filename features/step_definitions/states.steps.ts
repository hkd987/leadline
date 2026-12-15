// Steps for the stale-reason, assessment and verdict rules of features/core/states.feature.
import assert from 'node:assert/strict';
import { Before, Given, Then, When } from '@cucumber/cucumber';
import type { Assessment, Entry, Hashes, Mode, Rule } from '../../packages/core/src/index.ts';
import { FAIL, PASS, WARN, assess, staleReasons, verdictFor, verdictName } from '../../packages/core/src/index.ts';

const CURRENT: Hashes = { sourceHash: 'sha256:new', ruleHash: 'sha256:rule' };

let recorded: Hashes | undefined;
let reasons: readonly string[] = [];
let rules: Rule[] = [];
let entries: Entry[] = [];
let assessments: readonly Assessment[] = [];

Before(() => {
  recorded = undefined;
  reasons = [];
  rules = [];
  entries = [];
  assessments = [];
});

const split = (key: string): [string, string] => {
  const [symbol = '', ruleId = ''] = key.split('#');
  return [symbol, ruleId];
};

function evidence(key: string, hashes: Hashes): Entry {
  const [symbol, ruleId] = split(key);
  return {
    schemaVersion: 1,
    symbol,
    language: 'typescript',
    file: `src/domain/${symbol}.ts`,
    ruleId,
    rule: ruleId,
    pattern: 'bounds',
    ...hashes,
    result: 'proved',
    outcome: 'no bug found in the encoding',
    lane: 'breeze',
    theorem: `${symbol}_ok`,
    codeProofCommit: 'cfc4616452dbd273e2a14286441f40b89d174c9f',
    leanToolchain: 'leanprover/lean4:v4.35.0',
    evidencePath: `.leadline/evidence/${symbol}/${ruleId}`,
    recordedAt: '2026-12-15T00:00:00.000Z',
  };
}

function rule(key: string): Rule {
  const [symbol, ruleId] = split(key);
  return { symbol, alsoProves: [], ruleId, pattern: 'bounds', text: ruleId, assumes: [], scenarios: [], location: { file: 'features/a.feature', line: 1 } };
}

Given('evidence recorded with the source hash {string} and the rule hash {string}', (sourceHash: string, ruleHash: string) => {
  recorded = { sourceHash, ruleHash };
});
When('the current hashes are {string} and {string}', (sourceHash: string, ruleHash: string) => {
  assert.ok(recorded);
  reasons = staleReasons(evidence('fee#rule', recorded), { sourceHash, ruleHash });
});
Then('the evidence has {int} stale reasons', (n: number) => {
  assert.equal(reasons.length, n);
});

Given('rules {string} and {string}, and proved evidence for {string} and {string}', (a: string, b: string, c: string, d: string) => {
  rules = [rule(a), rule(b)];
  entries = [evidence(c, CURRENT), evidence(d, CURRENT)];
});
When('Leadline assesses them', () => {
  assessments = assess({
    rules,
    current: new Map(rules.map((r) => [`${r.symbol}#${r.ruleId}`, CURRENT])),
    entries,
    rechecks: new Map(),
  });
});
Then('the assessments are {string}', (expected: string) => {
  assert.equal(assessments.map((a) => `${a.key} ${a.state}`).join(', '), expected);
});

const MODES: readonly Mode[] = ['advisory', 'enforced'];
Then('a {string} rule gets {string} in advisory mode and {string} in enforced mode', (state: string, advisory: string, enforced: string) => {
  assert.deepEqual(MODES.map((mode) => verdictName(verdictFor(state as Parameters<typeof verdictFor>[0], mode, false))), [advisory, enforced]);
});
Then('the verdicts 0, 1 and 2 are named {string}, {string} and {string}', (a: string, b: string, c: string) => {
  assert.deepEqual([PASS, WARN, FAIL].map(verdictName), [a, b, c]);
});
