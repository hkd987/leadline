// Shared wording for reports. Leadline says "rule proved on model (Breeze)", never "verified" or
// "guaranteed": a proof holds on Breeze's model of the function, under the rule's Assumes: lines.
import type { Assessment, Entry, Problem, Rule, State } from '@leadline/core';
import { STATES, summarize } from '@leadline/core';

export const STATE_TEXT: Readonly<Record<State, string>> = {
  proved: 'rule proved on model (Breeze)',
  refuted: 'counterexample found on model (Breeze)',
  inconclusive: 'inconclusive: nothing was established',
  stale: 'evidence is out of date',
  missing: 'no evidence yet',
  'recheck-failed': 'evidence failed the re-check',
  orphaned: 'evidence for a rule that no longer exists',
  unresolved: 'the @proves symbol matches no domain function',
};

/** A proof whose Breeze outcome rests on assumptions (`under` rows in LEDGER.md) rather than an exact encoding. */
export const PROVED_UNDER_ASSUMPTIONS = 'rule proved on model (Breeze), under assumptions: see LEDGER.md';

/** Whether a proved rule rests on assumptions: Breeze's "no bug found in the encoding, under assumptions". */
export function underAssumptions(a: Assessment): boolean {
  return a.state === 'proved' && a.entry?.outcome.includes('under assumptions') === true;
}

export const SCOPE_NOTE =
  'A proved rule holds on Breeze\'s model of the function under its Assumes: lines; it says nothing about I/O, adapters or the deployed system.';

export function json(value: unknown): string {
  return JSON.stringify(value, null, 2);
}

export function formatProblem(p: Problem): string {
  const where = p.location === undefined ? '' : `${p.location.file}:${p.location.line}: `;
  return `${where}${p.severity} ${p.code}: ${p.message}`;
}

export const isError = (p: Problem): boolean => p.severity === 'error';

/** The words after the state in a report line. */
export function detail(a: Assessment, notes: readonly string[] = []): string {
  const signOff = a.state === 'inconclusive' && a.entry?.signOff !== undefined ? [`signed off by ${a.entry.signOff.reviewer}`] : [];
  const text = a.reasons.length > 0 ? a.reasons : [underAssumptions(a) ? PROVED_UNDER_ASSUMPTIONS : STATE_TEXT[a.state]];
  return [...text, ...signOff, ...notes].join('; ');
}

/** Rows as aligned columns, two spaces apart. */
export function columns(rows: readonly (readonly string[])[]): readonly string[] {
  const width = (i: number): number => Math.max(0, ...rows.map((r) => r.slice(i, i + 1).join('').length));
  return rows.map((row) => row.map((cell, i) => (i === row.length - 1 ? cell : cell.padEnd(width(i)))).join('  '));
}

/** Counts as "2 proved (1 under assumptions), 1 stale", leaving out zeros, or "none". */
export function countText(assessments: readonly Assessment[]): string {
  const summary = summarize(assessments.map((a) => a.state));
  const under = assessments.filter(underAssumptions).length;
  const parts = STATES.filter((s) => summary[s] > 0).map((s) => `${summary[s]} ${s}${s === 'proved' && under > 0 ? ` (${under} under assumptions)` : ''}`);
  return parts.length === 0 ? 'none' : parts.join(', ');
}

export function ruleJson(rule: Rule): Record<string, unknown> {
  return {
    symbol: rule.symbol,
    alsoProves: rule.alsoProves,
    ruleId: rule.ruleId,
    pattern: rule.pattern,
    rule: rule.text,
    assumes: rule.assumes,
    scenarios: rule.scenarios,
    feature: rule.location,
  };
}

export function assessmentJson(a: Assessment, extra: Record<string, unknown> = {}): Record<string, unknown> {
  const entry: Entry | undefined = a.entry;
  return {
    key: a.key,
    state: a.state,
    reasons: a.reasons,
    ...(a.rule === undefined ? {} : { rule: ruleJson(a.rule) }),
    ...(entry === undefined ? {} : { evidencePath: entry.evidencePath, outcome: entry.outcome, underAssumptions: underAssumptions(a), recordedAt: entry.recordedAt }),
    ...extra,
  };
}

/** "1 rule", "2 rules". */
export const plural = (n: number, word: string): string => `${n} ${word}${n === 1 ? '' : 's'}`;

/** Code-point order, the same on every machine. */
export const compareText = (a: string, b: string): number => Number(a > b) - Number(a < b);
