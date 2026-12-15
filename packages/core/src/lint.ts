import type { Language, Location, Mode, Problem, Rule, Scope } from './model.ts';

/** Facts about one tagged function that lint needs, as a language adapter reports them. */
export interface FunctionFacts {
  readonly id: string;
  readonly language: Language;
  readonly file: string;
  readonly line: number;
  readonly isAsync: boolean;
  readonly nondeterminism: readonly string[];
  /** Imports of the function's file, as written. */
  readonly imports: readonly string[];
}

const TS_IO = new Set([
  'fs', 'fs/promises', 'http', 'https', 'http2', 'net', 'dgram', 'dns', 'tls', 'child_process', 'cluster', 'worker_threads',
  'readline', 'os', 'process', 'stream', 'vm', 'timers', 'perf_hooks', 'axios', 'node-fetch', 'undici', 'pg', 'mysql', 'mysql2',
  'mongodb', 'mongoose', 'redis', 'ioredis', '@prisma/client', 'typeorm', 'sequelize', 'knex', 'express', 'fastify',
]);
const TS_IO_PREFIXES = ['node:', '@aws-sdk/', '@google-cloud/', '@azure/'];

const PY_IO = new Set([
  'os', 'io', 'sys', 'socket', 'subprocess', 'requests', 'httpx', 'urllib', 'http', 'sqlite3', 'psycopg', 'psycopg2', 'asyncio',
  'aiohttp', 'boto3', 'pathlib', 'shutil', 'tempfile', 'threading', 'multiprocessing', 'random', 'time', 'sqlalchemy', 'redis',
]);

const JAVA_IO_PREFIXES = [
  'java.io.', 'java.nio.', 'java.net.', 'java.sql.', 'javax.sql.', 'java.util.concurrent.', 'java.util.Random', 'java.security.SecureRandom',
  'java.time.Clock', 'org.springframework.', 'jakarta.persistence.', 'javax.persistence.', 'java.net.http.',
];

/** Joins a relative module specifier onto a file's folder, normalizing `.` and `..`. */
export function resolveRelative(fromFile: string, specifier: string): string {
  const parts = fromFile.split('/').slice(0, -1);
  for (const part of specifier.split('/')) {
    if (part === '..') {
      parts.pop();
    } else if (part !== '.' && part !== '') {
      parts.push(part);
    }
  }
  return parts.join('/');
}

/**
 * The file a Python relative import names: `.adapters` from `pkg/domain/fee.py` is
 * `pkg/domain/adapters.py`, and a bare `.` is the package's `__init__.py`.
 */
function pythonRelative(fromFile: string, module: string): string {
  const rest = module.replace(/^\.+/u, '');
  const dots = module.length - rest.length;
  const path = [...Array.from({ length: dots - 1 }, () => '..'), ...rest.split('.').filter((p) => p.length > 0)];
  const target = resolveRelative(fromFile, path.join('/'));
  return rest.length === 0 ? `${target}/__init__.py` : `${target}.py`;
}

/**
 * Why an import ties a function to I/O or an adapter, or undefined if it does not. `inDomain`
 * says whether a project file is inside the domain globs.
 */
export function adapterImport(language: Language, file: string, specifier: string, inDomain: (path: string) => boolean): string | undefined {
  switch (language) {
    case 'typescript': {
      if (specifier.startsWith('.')) {
        const target = resolveRelative(file, specifier);
        const withExtension = /\.[cm]?[jt]sx?$/u.test(target) ? target : `${target}.ts`;
        return inDomain(withExtension) ? undefined : `imports ${specifier}, which is outside the domain globs`;
      }
      return TS_IO.has(specifier) || TS_IO_PREFIXES.some((p) => specifier.startsWith(p)) ? `imports ${specifier}, an I/O module` : undefined;
    }
    case 'python': {
      if (specifier.startsWith('.')) {
        return inDomain(pythonRelative(file, specifier)) ? undefined : `imports ${specifier}, which is outside the domain globs`;
      }
      const top = specifier.split('.', 1).join('');
      return PY_IO.has(top) ? `imports ${specifier}, an I/O module` : undefined;
    }
    case 'java':
      return JAVA_IO_PREFIXES.some((p) => specifier.startsWith(p)) ? `imports ${specifier}, an I/O module` : undefined;
  }
}

export interface LintInput {
  readonly rules: readonly Rule[];
  /** Facts per `@proves` symbol that resolved. */
  readonly functions: ReadonlyMap<string, FunctionFacts>;
  readonly minRulesPerFunction: number;
  readonly inDomain: (path: string) => boolean;
}

/**
 * Findings about tagged functions: v1 proves pure, synchronous functions only, so async
 * functions, clock and randomness reads, and imports of I/O or adapters are flagged.
 */
export function lintFunctions(input: LintInput): readonly Problem[] {
  const problems: Problem[] = [];
  const symbols = [...new Set(input.rules.flatMap((r) => [r.symbol, ...r.alsoProves]))].sort();
  for (const symbol of symbols) {
    const facts = input.functions.get(symbol);
    if (facts === undefined) {
      continue;
    }
    const location: Location = { file: facts.file, line: facts.line };
    const warn = (code: string, message: string): void => {
      problems.push({ severity: 'warning', code, message: `${symbol}: ${message}`, location });
    };
    if (facts.isAsync) {
      warn('async-function', 'is async; v1 proves synchronous functions only');
    }
    for (const read of facts.nondeterminism) {
      warn('nondeterministic', `reads ${read}; pass the value in as an argument so the function stays pure`);
    }
    for (const specifier of facts.imports) {
      const why = adapterImport(facts.language, facts.file, specifier, input.inDomain);
      if (why !== undefined) {
        warn('imports-adapter', `its file ${why}; v1 proves pure functions only`);
      }
    }
    const count = input.rules.filter((r) => r.symbol === symbol || r.alsoProves.includes(symbol)).length;
    if (count < input.minRulesPerFunction) {
      warn('too-few-rules', `has ${count} rule${count === 1 ? '' : 's'}; the policy asks for at least ${input.minRulesPerFunction}`);
    }
  }
  return problems;
}

/** A function found in the domain globs, whether or not a rule names it. */
export interface DomainFunction {
  /** Stable id, such as `src/domain/fee.ts#calculateFee`. */
  readonly id: string;
  readonly file: string;
  readonly line: number;
  readonly exported: boolean;
}

/**
 * With `policy.scope` "exported", each exported function in the domain globs that no rule proves:
 * a warning in advisory mode and an error in enforced mode, as a rule without evidence would be.
 * With "tagged", only the functions that rules name are checked, so there is nothing to report.
 */
export function unprovedExports(scope: Scope, mode: Mode, functions: readonly DomainFunction[], proved: ReadonlySet<string>): readonly Problem[] {
  if (scope === 'tagged') {
    return [];
  }
  return functions
    .filter((f) => f.exported && !proved.has(f.id))
    .map((f) => ({
      severity: mode === 'enforced' ? 'error' : 'warning',
      code: 'no-rule',
      message: `${f.id} is exported from the domain, but no rule proves it; policy.scope "exported" asks for a rule on each exported function`,
      location: { file: f.file, line: f.line },
    }));
}
