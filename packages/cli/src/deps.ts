import type { Result } from '@leadline/core';
import type {
  BreezeReader, Clock, FeatureParser, FileSystem, Git, GlobMatcher, Hasher, Output, ProofChecker, ReplayRunner, SourceIndexer,
} from '@leadline/ports';

/** Everything a command needs from outside, wired from the adapters in bin.ts and faked in tests. */
export interface Deps {
  readonly output: Output;
  readonly cwd: string;
  readonly env: Readonly<Record<string, string | undefined>>;
  readonly fileSystem: (root: string) => FileSystem;
  readonly matcher: GlobMatcher;
  readonly parser: FeatureParser;
  readonly indexer: () => Promise<Result<SourceIndexer, string>>;
  readonly hasher: Hasher;
  readonly clock: Clock;
  readonly git: (root: string) => Git;
  readonly breeze: BreezeReader;
  /** The Breeze folder inside a code-proof checkout or installed skill folder. */
  readonly findBreeze: (dir: string) => string | undefined;
  readonly toolchain: (breezeDir: string) => string | undefined;
  readonly checker: (breezeDir: string) => ProofChecker;
  readonly replayer: (breezeDir: string) => ReplayRunner;
}
