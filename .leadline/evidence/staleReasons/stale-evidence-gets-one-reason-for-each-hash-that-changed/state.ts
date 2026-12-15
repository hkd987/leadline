import { ruleKey } from './gherkin.ts';
import type { Entry, Mode, Rule } from './model.ts';

/** What `verify` found for one rule or piece of evidence (spec: States and what CI does). */
export const STATES = ['proved', 'stale', 'missing', 'refuted', 'inconclusive', 'recheck-failed', 'orphaned', 'unresolved'] as const;
export type State = (typeof STATES)[number];

export type Recheck = 'passed' | 'failed' | 'not-run';

export interface Hashes {
  readonly sourceHash: string;
  readonly ruleHash: string;
}

/**
 * One rule as it stands now, with its evidence if any, or one piece of evidence
 * whose rule no longer exists.
 */
export type Observation =
  | {
      readonly kind: 'rule';
      /** Current hashes; undefined when the rule's symbol does not resolve to a function. */
      readonly current: Hashes | undefined;
      readonly entry: Entry | undefined;
      readonly recheck: Recheck;
    }
  | { readonly kind: 'orphan'; readonly entry: Entry };

/** Every observation yields exactly one state. */
export function classifyEntry(observation: Observation): State {
  if (observation.kind === 'orphan') {
    return 'orphaned';
  }
  const { current, entry, recheck } = observation;
  if (current === undefined) {
    return 'unresolved';
  }
  if (entry === undefined) {
    return 'missing';
  }
  if (entry.sourceHash !== current.sourceHash || entry.ruleHash !== current.ruleHash) {
    return 'stale';
  }
  if (recheck === 'failed') {
    return 'recheck-failed';
  }
  return entry.result;
}

/** Why evidence is stale, in plain words. Empty when it is not. */
export function staleReasons(entry: Entry, current: Hashes): readonly string[] {
  return [
    ...(entry.sourceHash === current.sourceHash ? [] : ['the function or a function it calls changed']),
    ...(entry.ruleHash === current.ruleHash ? [] : ['the rule or its Assumes: lines changed']),
  ];
}

export interface Assessment {
  readonly key: string;
  readonly state: State;
  readonly rule?: Rule;
  readonly entry?: Entry;
  readonly reasons: readonly string[];
}

export interface AssessInput {
  readonly rules: readonly Rule[];
  /** Current hashes per rule key; a missing key means the symbol did not resolve. */
  readonly current: ReadonlyMap<string, Hashes>;
  readonly entries: readonly Entry[];
  /** Re-check results per rule key; a missing key means not run. */
  readonly rechecks: ReadonlyMap<string, Recheck>;
}

/** Pairs rules with evidence and classifies each pair, plus every orphaned entry. Sorted by key. */
export function assess(input: AssessInput): readonly Assessment[] {
  const entries = new Map(input.entries.map((e) => [ruleKey(e), e]));
  const out: Assessment[] = [];
  for (const rule of input.rules) {
    const key = ruleKey(rule);
    const current = input.current.get(key);
    const entry = entries.get(key);
    entries.delete(key);
    const state = classifyEntry({ kind: 'rule', current, entry, recheck: input.rechecks.get(key) ?? 'not-run' });
    const reasons = state === 'stale' && entry !== undefined && current !== undefined ? staleReasons(entry, current) : [];
    out.push({ key, state, rule, ...(entry === undefined ? {} : { entry }), reasons });
  }
  for (const [key, entry] of entries) {
    out.push({ key, state: 'orphaned', entry, reasons: ['no rule with this symbol and rule id exists'] });
  }
  return out.sort((a, b) => (a.key < b.key ? -1 : a.key > b.key ? 1 : 0));
}

/** Verdicts, ordered by severity so the worst can be taken with max. */
export const PASS = 0 as const;
export const WARN = 1 as const;
export const FAIL = 2 as const;
export type Verdict = typeof PASS | typeof WARN | typeof FAIL;

export function verdictName(verdict: Verdict): 'pass' | 'warn' | 'fail' {
  return verdict === PASS ? 'pass' : verdict === WARN ? 'warn' : 'fail';
}

/** The verdict for one state under a mode (spec: States and what CI does). */
export function verdictFor(state: State, mode: Mode, signedOff: boolean): Verdict {
  switch (state) {
    case 'proved':
      return PASS;
    case 'refuted':
    case 'recheck-failed':
    case 'unresolved':
      return FAIL;
    case 'stale':
    case 'missing':
    case 'orphaned':
      return mode === 'advisory' ? WARN : FAIL;
    case 'inconclusive':
      return mode === 'advisory' || signedOff ? WARN : FAIL;
  }
}

/** The worst verdict over all assessments. Adding a failing one never turns a failing check into a pass. */
export function evaluatePolicy(verdicts: readonly Verdict[]): Verdict {
  let worst: Verdict = PASS;
  for (const v of verdicts) {
    if (v > worst) {
      worst = v;
    }
  }
  return worst;
}

export type Summary = Readonly<Record<State, number>> & { readonly total: number };

/** Counts per state. The counts sum to the number of states given. */
export function summarize(states: readonly State[]): Summary {
  const counts: Record<State, number> = {
    proved: 0, stale: 0, missing: 0, refuted: 0, inconclusive: 0, 'recheck-failed': 0, orphaned: 0, unresolved: 0,
  };
  for (const s of states) {
    counts[s] += 1;
  }
  return { ...counts, total: states.length };
}
