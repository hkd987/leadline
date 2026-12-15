// Interfaces for everything the core and the commands need from outside.
// Implementations live in @leadline/adapters; tests use in-memory fakes.
import type { Declaration, Language, ParsedFeature, Result } from '@leadline/core';

export interface IoError {
  readonly path: string;
  readonly message: string;
}

/** Paths are relative to the root given to the adapter, with `/` separators. */
export interface FileSystem {
  readText(path: string): Promise<Result<string, IoError>>;
  writeText(path: string, text: string): Promise<Result<undefined, IoError>>;
  exists(path: string): Promise<boolean>;
  /** Files matching any of the globs, sorted. */
  glob(patterns: readonly string[]): Promise<readonly string[]>;
  /** Replaces `to` with a copy of the files under `from` that `keep` accepts; returns the copied paths relative to `to`, sorted. */
  replaceDir(from: string, to: string, keep: (relativePath: string) => boolean): Promise<Result<readonly string[], IoError>>;
  /** Absolute form of a path, for handing to external tools. */
  absolute(path: string): string;
}

export interface GlobMatcher {
  matches(path: string, patterns: readonly string[]): boolean;
}

export interface FeatureParser {
  parse(file: string, text: string): Result<ParsedFeature, string>;
}

/** A function or method found in a domain source file, with the facts lint and hashing need. */
export interface SourceDeclaration extends Declaration {
  readonly language: Language;
  readonly file: string;
  readonly line: number;
  readonly exported: boolean;
  readonly isAsync: boolean;
  /** Hash of the declaration's syntax tree, ignoring whitespace and comments. */
  readonly ownHash: string;
  /** Names of functions it calls, unresolved. */
  readonly calls: readonly string[];
  /** Clock, randomness or similar reads found in its body, such as `Date.now`. */
  readonly nondeterminism: readonly string[];
}

export interface SourceFile {
  readonly language: Language;
  readonly path: string;
  readonly declarations: readonly SourceDeclaration[];
  /** Module specifiers the file imports, as written. */
  readonly imports: readonly string[];
}

export interface SourceIndexer {
  index(language: Language, path: string, text: string): Promise<Result<SourceFile, string>>;
}

export interface Hasher {
  /** `sha256:<hex>` of the UTF-8 text. */
  sha256(text: string): string;
}

export interface Git {
  /** Files changed between `ref` and the working tree, including untracked files. */
  changedFiles(ref: string): Promise<Result<readonly string[], string>>;
  /** The commit checked out, when the root is the top of a git checkout; undefined when it is not one, or git fails. */
  head(): Promise<string | undefined>;
}

export interface Clock {
  /** The current time as an ISO 8601 UTC string. */
  now(): string;
}

/** What a Breeze run folder says about one rule (code-proof's breeze lane). */
export interface BreezeRun {
  readonly dir: string;
  readonly name: string;
  readonly entryFunction: string;
  /** The REPORT.md headline outcome, verbatim. */
  readonly outcome: string;
  readonly result: 'proved' | 'refuted' | 'inconclusive';
  readonly theorem?: string;
  readonly semantics: readonly string[];
  readonly frozenHash?: string;
  /** Files of the run to keep as evidence, relative to the run folder. */
  readonly evidenceFiles: readonly string[];
  readonly witness?: string;
  /** INPUT.md, verbatim: the function, its source and the rule as the run quoted them. */
  readonly input: string;
}

export interface BreezeReader {
  read(dir: string): Promise<Result<BreezeRun, readonly string[]>>;
}

export type CheckOutcome =
  | {
      readonly kind: 'passed';
      readonly theorem: string;
      readonly verdict: 'proof' | 'refutation';
      /** True when an earlier pass on this machine was remembered instead of running the checker. */
      readonly cached?: boolean;
    }
  | { readonly kind: 'failed'; readonly reason: string }
  | { readonly kind: 'unavailable'; readonly reason: string };

/**
 * Where a checker remembers passed checks on this machine. A pass is remembered by everything its
 * verdict depends on: the checked files, the code-proof commit and the Lean toolchain.
 */
export interface CheckCache {
  readonly dir: string;
  /** The commit of the code-proof copy the checker runs from. */
  readonly codeProofCommit: string;
}

/** Re-checks one Verify.lean with code-proof's checker (Lean compile plus audit). */
export interface ProofChecker {
  check(verifyFile: string): Promise<CheckOutcome>;
}

/** What an evidence folder's differential test (`difftest/run.sh`) said about the live code. */
export type DifftestOutcome =
  /** Every input agreed; `cached` when an earlier agreement on this machine was remembered. */
  | { readonly kind: 'agreed'; readonly cached?: boolean }
  | { readonly kind: 'disagreed'; readonly detail: string }
  /** Some input failed to run, or the test itself broke: no agreement was shown. */
  | { readonly kind: 'failed'; readonly reason: string }
  /** The test says it cannot run on this machine, such as a missing sanitizer. */
  | { readonly kind: 'not-checkable'; readonly reason: string }
  /** The evidence has no differential test. */
  | { readonly kind: 'none' };

/** Re-runs a differential test, comparing the Lean model with the live code on the run's inputs. */
export interface DifftestRunner {
  /** `liveFiles` (absolute) take the place of the run's copies of the same name. */
  run(evidenceDir: string, projectRoot: string, liveFiles: readonly string[]): Promise<DifftestOutcome>;
}

export type ReplayOutcome =
  | { readonly kind: 'reproduced' }
  | { readonly kind: 'not-reproduced' }
  | { readonly kind: 'not-run'; readonly reason: string }
  | { readonly kind: 'error'; readonly reason: string };

/**
 * Runs the replay scripts in an evidence folder, in the language's own runtime. Replays see the
 * project's root folder in the `LEADLINE_REPO` environment variable, to import the original source.
 */
export interface ReplayRunner {
  replay(evidenceDir: string, projectRoot: string): Promise<ReplayOutcome>;
}

export interface Output {
  out(text: string): void;
  err(text: string): void;
}
