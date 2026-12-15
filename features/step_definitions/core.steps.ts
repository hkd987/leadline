// Step definitions for Leadline's own rules. They run the core directly; the proofs of the same
// rules live under .leadline/evidence once recorded.
import assert from 'node:assert/strict';
import { Before, Given, Then, When } from '@cucumber/cucumber';
import type { Entry, Hashes, Recheck, State, Verdict } from '../../packages/core/src/index.ts';
import {
  FAIL, PASS, WARN, classifyEntry, decodeEntry, encodeEntry, evaluatePolicy, normalizeRuleText, summarize,
} from '../../packages/core/src/index.ts';

const CURRENT: Hashes = { sourceHash: 'sha256:new', ruleHash: 'sha256:rule' };
const VERDICTS: Readonly<Record<string, Verdict>> = { pass: PASS, warn: WARN, fail: FAIL };

let entry: Entry | undefined;
let recheck: Recheck = 'not-run';
let state: State | undefined;
let verdicts: Verdict[] = [];
let states: State[] = [];
let counts: ReturnType<typeof summarize> | undefined;
let decoded: unknown;
let texts: string[] = [];

Before(() => {
  entry = undefined;
  recheck = 'not-run';
  state = undefined;
  verdicts = [];
  states = [];
  counts = undefined;
  decoded = undefined;
  texts = [];
});

function sampleEntry(symbol: string, result: Entry['result'], sourceHash = CURRENT.sourceHash): Entry {
  return {
    schemaVersion: 1,
    symbol,
    language: 'typescript',
    file: `src/domain/${symbol}.ts`,
    ruleId: 'rule',
    rule: 'The rule',
    pattern: 'bounds',
    sourceHash,
    ruleHash: CURRENT.ruleHash,
    result,
    outcome: result === 'proved' ? 'no bug found in the encoding' : 'bug confirmed',
    lane: 'breeze',
    theorem: `${symbol}_${result === 'proved' ? 'ok' : 'not_ok'}`,
    codeProofCommit: '9cbd5975b9fc52908368241c27036e5a1c44b74c',
    leanToolchain: 'leanprover/lean4:v4.35.0',
    evidencePath: `.leadline/evidence/${symbol}/rule`,
    recordedAt: '2026-12-15T00:00:00.000Z',
  };
}

const list = (text: string): string[] => text.split(',').map((s) => s.trim());

Given('a rule whose function resolves', () => undefined);
Given('no evidence for the rule', () => {
  entry = undefined;
});
Given('proved evidence for an older version of the function', () => {
  entry = sampleEntry('fee', 'proved', 'sha256:old');
});
Given('proved evidence for the current function', () => {
  entry = sampleEntry('fee', 'proved');
});
Given('the re-check failed', () => {
  recheck = 'failed';
});
When('Leadline classifies the rule', () => {
  state = classifyEntry({ kind: 'rule', current: CURRENT, entry, recheck });
});
Then('the state is {string}', (expected: string) => {
  assert.equal(state, expected);
});

Given('the verdicts {string}', (text: string) => {
  verdicts = list(text).map((v) => VERDICTS[v] ?? assert.fail(`unknown verdict ${v}`));
});
When('the verdict {string} is added', (v: string) => {
  const before = evaluatePolicy(verdicts);
  verdicts.push(VERDICTS[v] ?? assert.fail(`unknown verdict ${v}`));
  assert.ok(evaluatePolicy(verdicts) >= before);
});
Then('the check verdict is {string}', (expected: string) => {
  assert.equal(evaluatePolicy(verdicts), VERDICTS[expected]);
});

Given('the states {string}', (text: string) => {
  states = list(text) as State[];
});
When('Leadline summarizes them', () => {
  counts = summarize(states);
});
Then('the counts sum to {int}', (total: number) => {
  assert.ok(counts);
  const { total: reported, ...perState } = counts;
  assert.equal(Object.values(perState).reduce((a, b) => a + b, 0), total);
  assert.equal(reported, total);
});
Then('{int} are {string}', (n: number, s: string) => {
  assert.equal(counts?.[s as State], n);
});

Given('a proved entry for {string}', (symbol: string) => {
  entry = sampleEntry(symbol, 'proved');
});
Given('a refuted entry for {string} with the counterexample {string}', (symbol: string, inputs: string) => {
  entry = { ...sampleEntry(symbol, 'refuted'), counterexample: { inputs } };
});
When('it is encoded to JSON text and decoded again', () => {
  assert.ok(entry);
  const result = decodeEntry(JSON.parse(JSON.stringify(encodeEntry(entry))) as unknown);
  assert.ok(result.ok, result.ok ? '' : result.error.join('; '));
  decoded = result.value;
});
Then('the decoded entry equals the original', () => {
  assert.deepEqual(decoded, entry);
});

Given('the rule text {string}', (text: string) => {
  texts = [text];
});
When('it is normalized twice', () => {
  const [text = ''] = texts;
  const once = normalizeRuleText(text);
  texts = [once, normalizeRuleText(once)];
});
Then('both results are {string}', (expected: string) => {
  assert.deepEqual(texts, [expected, expected]);
});
