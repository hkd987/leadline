import type { Config, Entry, FunctionFacts, Hashes, ParsedFeature, Problem, Result, Rule } from '@leadline/core';
import {
  CONFIG_FILE, ENTRY_FILE, EVIDENCE_DIR, LANGUAGES, callClosure, decodeConfig, decodeEntry, err, matchSymbol, ok, parseSymbolRef,
  readRules, ruleHashInput, ruleKey, unprovedExports,
} from '@leadline/core';
import type { FileSystem, SourceDeclaration, SourceFile } from '@leadline/ports';
import type { Deps } from './deps.ts';

export interface Project {
  /** Absolute folder of the config file; every project path is relative to it. */
  readonly root: string;
  readonly fs: FileSystem;
  readonly config: Config;
}

function parseJson(text: string): Result<unknown, string> {
  try {
    return ok(JSON.parse(text) as unknown);
  } catch (e) {
    return err((e as Error).message);
  }
}

/** Reads and validates the config file named by `--config`, or `leadline.json` in the working folder. */
export async function loadProject(deps: Deps, configFlag: string | undefined): Promise<Result<Project, string>> {
  const configPath = configFlag ?? CONFIG_FILE;
  const cwd = deps.fileSystem(deps.cwd);
  const text = await cwd.readText(configPath);
  if (!text.ok) {
    return err(`Cannot read ${configPath}: ${text.error.message}. Run "leadline init" to create it.`);
  }
  const json = parseJson(text.value);
  if (!json.ok) {
    return err(`${configPath} is not valid JSON: ${json.error}`);
  }
  const config = decodeConfig(json.value);
  if (!config.ok) {
    return err(`${configPath} is invalid:\n${config.error.map((e) => `  - ${e}`).join('\n')}`);
  }
  const root = cwd.absolute(`${configPath}/..`);
  return ok({ root, fs: deps.fileSystem(root), config: config.value });
}

/** A rule whose `@proves` symbols all resolved to domain functions. */
export interface Resolved {
  readonly rule: Rule;
  readonly primary: SourceDeclaration;
  readonly declarations: readonly SourceDeclaration[];
  readonly hashes: Hashes;
  /** Files of the functions the source hash covers. */
  readonly files: readonly string[];
}

export interface Analysis {
  readonly rules: readonly Rule[];
  readonly resolved: ReadonlyMap<string, Resolved>;
  readonly entries: readonly Entry[];
  readonly facts: ReadonlyMap<string, FunctionFacts>;
  readonly problems: readonly Problem[];
}

async function readFeatures(project: Project, deps: Deps, problems: Problem[]): Promise<readonly ParsedFeature[]> {
  const features: ParsedFeature[] = [];
  for (const file of await project.fs.glob(project.config.features)) {
    const text = await project.fs.readText(file);
    const parsed = text.ok ? deps.parser.parse(file, text.value) : err(`${file}: ${text.error.message}`);
    if (parsed.ok) {
      features.push(parsed.value);
    } else {
      problems.push({ severity: 'error', code: 'feature-unreadable', message: parsed.error, location: { file, line: 1 } });
    }
  }
  return features;
}

async function readSources(project: Project, deps: Deps, problems: Problem[]): Promise<Result<readonly SourceFile[], string>> {
  const indexer = await deps.indexer();
  if (!indexer.ok) {
    return indexer;
  }
  const files: SourceFile[] = [];
  for (const language of LANGUAGES) {
    const globs = project.config.domain[language];
    for (const path of globs === undefined ? [] : await project.fs.glob(globs)) {
      const text = await project.fs.readText(path);
      const indexed = text.ok ? await indexer.value.index(language, path, text.value) : err(`${path}: ${text.error.message}`);
      if (indexed.ok) {
        files.push(indexed.value);
      } else {
        problems.push({ severity: 'error', code: 'source-unreadable', message: indexed.error, location: { file: path, line: 1 } });
      }
    }
  }
  return ok(files);
}

async function readEntries(project: Project, problems: Problem[]): Promise<readonly Entry[]> {
  const entries: Entry[] = [];
  const seen = new Set<string>();
  for (const file of await project.fs.glob([`${EVIDENCE_DIR}/**/${ENTRY_FILE}`])) {
    const fail = (message: string): void => {
      problems.push({ severity: 'error', code: 'invalid-entry', message: `${file}: ${message}`, location: { file, line: 1 } });
    };
    const text = await project.fs.readText(file);
    const json = text.ok ? parseJson(text.value) : err(text.error.message);
    const entry = json.ok ? decodeEntry(json.value) : err([json.error]);
    if (!entry.ok) {
      fail(entry.error.join('; '));
    } else if (`${entry.value.evidencePath}/${ENTRY_FILE}` !== file) {
      fail(`evidencePath is ${entry.value.evidencePath}, but the entry is in ${file.slice(0, -ENTRY_FILE.length - 1)}`);
    } else if (seen.has(ruleKey(entry.value))) {
      fail(`a second entry for ${ruleKey(entry.value)}`);
    } else {
      seen.add(ruleKey(entry.value));
      entries.push(entry.value);
    }
  }
  return entries;
}

/** Callee ids per declaration: calls resolve by name within the language, preferring the same file. */
function callGraph(declarations: readonly SourceDeclaration[]): ReadonlyMap<string, readonly string[]> {
  const byName = new Map<string, SourceDeclaration[]>();
  for (const d of declarations) {
    const key = `${d.language}:${d.qualifiedPath.slice(-1).join('')}`;
    byName.set(key, [...(byName.get(key) ?? []), d]);
  }
  return new Map(
    declarations.map((d) => [
      d.id,
      d.calls.flatMap((name) => {
        const candidates = byName.get(`${d.language}:${name}`) ?? [];
        const sameFile = candidates.filter((c) => c.file === d.file);
        return (sameFile.length > 0 ? sameFile : candidates).map((c) => c.id);
      }),
    ]),
  );
}

function resolveSymbol(symbol: string, rule: Rule, declarations: readonly SourceDeclaration[], config: Config): Result<SourceDeclaration, Problem> {
  const fail = (code: string, message: string): Result<SourceDeclaration, Problem> =>
    err({ severity: 'error', code, message, location: rule.location });
  const ref = parseSymbolRef(symbol);
  if (!ref.ok) {
    return fail('bad-symbol', ref.error);
  }
  const match = matchSymbol(ref.value, declarations);
  if (match.ok) {
    return match;
  }
  if (match.error.kind === 'ambiguous') {
    return fail('ambiguous-symbol', `@proves:${symbol} matches ${match.error.candidates.join(', ')}; qualify it, such as module.name or Class.method(type).`);
  }
  const languages = LANGUAGES.filter((l) => config.domain[l] !== undefined).map((l) => `domain.${l}`);
  return fail('unresolved-symbol', `@proves:${symbol} matches no function in the domain globs (${languages.join(', ')}); adapters and I/O are out of scope.`);
}

/** Reads rules, domain sources and evidence, and resolves every rule to its functions and hashes. */
export async function analyze(project: Project, deps: Deps): Promise<Result<Analysis, string>> {
  const problems: Problem[] = [];
  const read = readRules(await readFeatures(project, deps, problems));
  problems.push(...read.problems);
  const sources = await readSources(project, deps, problems);
  if (!sources.ok) {
    return sources;
  }
  const declarations = sources.value.flatMap((f) => f.declarations);
  const calls = callGraph(declarations);
  const resolved = new Map<string, Resolved>();
  const facts = new Map<string, FunctionFacts>();
  const named = new Set<string>();
  for (const rule of read.rules) {
    const found: SourceDeclaration[] = [];
    for (const symbol of [rule.symbol, ...rule.alsoProves]) {
      const match = resolveSymbol(symbol, rule, declarations, project.config);
      if (match.ok) {
        found.push(match.value);
        named.add(match.value.id);
        const { id, language, file, line, isAsync, nondeterminism } = match.value;
        const imports = sources.value.filter((f) => f.path === file).flatMap((f) => f.imports);
        facts.set(symbol, { id, language, file, line, isAsync, nondeterminism, imports });
      } else {
        problems.push(match.error);
      }
    }
    const [primary] = found;
    if (primary === undefined || found.length !== 1 + rule.alsoProves.length) {
      continue;
    }
    const closure = new Set(callClosure(found.map((d) => d.id), calls));
    const covered = declarations.filter((d) => closure.has(d.id));
    resolved.set(ruleKey(rule), {
      rule,
      primary,
      declarations: found,
      hashes: {
        sourceHash: deps.hasher.sha256(
          covered
            .map((d) => `${d.id} ${d.ownHash}`)
            .sort()
            .join('\n'),
        ),
        ruleHash: deps.hasher.sha256(ruleHashInput(rule)),
      },
      files: [...new Set(covered.map((d) => d.file))].sort(),
    });
  }
  problems.push(...unprovedExports(project.config.policy.scope, project.config.policy.mode, declarations, named));
  const entries = await readEntries(project, problems);
  return ok({ rules: read.rules, resolved, entries, facts, problems });
}

/** Current hashes per rule key, for `assess`. */
export function currentHashes(analysis: Analysis): ReadonlyMap<string, Hashes> {
  return new Map([...analysis.resolved].map(([key, r]) => [key, r.hashes]));
}

export interface Opened {
  readonly project: Project;
  readonly analysis: Analysis;
}

/** Loads the project and analyzes it, or prints why it cannot and returns undefined (exit 2). */
export async function open(deps: Deps, configFlag: string | undefined): Promise<Opened | undefined> {
  const project = await loadProject(deps, configFlag);
  if (!project.ok) {
    deps.output.err(project.error);
    return undefined;
  }
  const analysis = await analyze(project.value, deps);
  if (!analysis.ok) {
    deps.output.err(analysis.error);
    return undefined;
  }
  return { project: project.value, analysis: analysis.value };
}

/** A copy of code-proof found on disk. */
export interface CodeProof {
  /** The checkout or installed skill folder. */
  readonly dir: string;
  /** Its Breeze folder, holding `bin/` and `lean/`. */
  readonly breeze: string;
  /** The commit checked out, when `dir` is the top of its own git checkout. */
  readonly commit: string | undefined;
}

/**
 * The code-proof copy to use: `--code-proof`, else `$LEADLINE_CODE_PROOF`, else `.leadline/code-proof`
 * in the project, else the skill installed for Claude Code or other agents. An explicit flag or
 * variable that holds no Breeze checker is an error; undefined means none found.
 */
export async function locateCodeProof(deps: Deps, project: Project, flag: string | undefined): Promise<Result<CodeProof | undefined, string>> {
  const explicit = flag ?? deps.env['LEADLINE_CODE_PROOF'];
  const home = deps.env['HOME'];
  const candidates =
    explicit !== undefined
      ? [deps.fileSystem(deps.cwd).absolute(explicit)]
      : [project.fs.absolute('.leadline/code-proof'), ...(home === undefined ? [] : [`${home}/.claude/skills/code-proof`, `${home}/.agents/skills/code-proof`])];
  for (const dir of candidates) {
    const breeze = deps.findBreeze(dir);
    if (breeze !== undefined) {
      return ok({ dir, breeze, commit: await deps.git(dir).head() });
    }
  }
  return explicit === undefined
    ? ok(undefined)
    : err(`${explicit} holds no Breeze checker (skills/code-proof/breeze/bin/breeze_check.py); point it at a code-proof checkout.`);
}

/** How to get a code-proof copy at the pinned commit. */
export const PIN_FIX =
  "Fetch the pinned commit into .leadline/code-proof with the Leadline plugin's bin/fetch-code-proof.sh, or pass --code-proof <dir> with a checkout of it.";

/** Why `copy` may not be the code-proof commit leadline.json pins; undefined when it is. */
export function pinMismatch(project: Project, copy: CodeProof): string | undefined {
  const pin = project.config.codeProof.commit;
  if (copy.commit === pin) {
    return undefined;
  }
  const at = copy.commit === undefined ? 'is not a git checkout, so its commit is unknown' : `is at commit ${copy.commit.slice(0, 12)}`;
  return `the code-proof copy in ${copy.dir} ${at}, but leadline.json pins ${pin.slice(0, 12)}.`;
}
