export const LANGUAGES = ['typescript', 'java', 'python'] as const;
export type Language = (typeof LANGUAGES)[number];

/** The rule catalog (spec: Rule catalog). */
export const PATTERNS = ['bounds', 'conservation', 'round-trip', 'idempotent', 'monotonic', 'total'] as const;
export type Pattern = (typeof PATTERNS)[number];

export const RESULTS = ['proved', 'refuted', 'inconclusive'] as const;
export type ProofResult = (typeof RESULTS)[number];

/** code-proof lanes Leadline can record evidence from. Only breeze is produced in v1. */
export const LANES = ['breeze', 'flight'] as const;
export type Lane = (typeof LANES)[number];

export const MODES = ['advisory', 'enforced'] as const;
export type Mode = (typeof MODES)[number];

/** Which functions need rules. Only tagged functions are supported in v1. */
export const SCOPES = ['tagged', 'exported'] as const;
export type Scope = (typeof SCOPES)[number];

export interface Location {
  readonly file: string;
  readonly line: number;
}

export type Severity = 'error' | 'warning';

/** A finding about the project, reported by lint, plan or verify. */
export interface Problem {
  readonly severity: Severity;
  readonly code: string;
  readonly message: string;
  readonly location?: Location;
}

/** A provable rule read from a feature file. */
export interface Rule {
  /** The primary `@proves` symbol; evidence is stored under it. */
  readonly symbol: string;
  /** Further `@proves` symbols the rule also constrains, such as the decoder in a round-trip rule. */
  readonly alsoProves: readonly string[];
  readonly ruleId: string;
  readonly pattern: Pattern;
  /** The rule line, normalized. */
  readonly text: string;
  /** `Assumes:` lines, normalized, without the prefix. */
  readonly assumes: readonly string[];
  readonly scenarios: readonly string[];
  readonly location: Location;
}

export interface Counterexample {
  /** The failing input, in source syntax. */
  readonly inputs: string;
  /** Path of the regression test written for it, relative to the repository root. */
  readonly regressionTest?: string;
}

export interface SignOff {
  readonly reviewer: string;
  readonly note?: string;
}

/** One `entry.json`: the evidence record for one rule (spec: Manifest entry). */
export interface Entry {
  readonly schemaVersion: 1;
  readonly symbol: string;
  readonly language: Language;
  readonly file: string;
  readonly ruleId: string;
  readonly rule: string;
  readonly pattern: Pattern;
  readonly sourceHash: string;
  readonly ruleHash: string;
  readonly result: ProofResult;
  /** The code-proof outcome headline, verbatim, such as "no bug found in the encoding". */
  readonly outcome: string;
  readonly counterexample?: Counterexample;
  readonly lane: Lane;
  readonly theorem?: string;
  readonly codeProofCommit: string;
  readonly leanToolchain: string;
  readonly evidencePath: string;
  readonly recordedAt: string;
  readonly durationSeconds?: number;
  readonly signOff?: SignOff;
}
