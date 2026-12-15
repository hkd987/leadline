import type { Json, JsonObject } from './json.ts';
import { isObject, reader } from './json.ts';
import type { Language, Mode, Scope } from './model.ts';
import { LANGUAGES, MODES, SCOPES } from './model.ts';
import type { Result } from './result.ts';
import { err, ok } from './result.ts';

export const CONFIG_SCHEMA_VERSION = 1;
export const CONFIG_FILE = 'leadline.json';

export interface Policy {
  readonly mode: Mode;
  readonly minRulesPerFunction: number;
  readonly scope: Scope;
}

export interface Config {
  readonly schemaVersion: 1;
  readonly features: readonly string[];
  readonly domain: Readonly<Partial<Record<Language, readonly string[]>>>;
  readonly codeProof: { readonly commit: string };
  readonly policy: Policy;
  /** Budget the agent skill spends on one rule before recording it as inconclusive. */
  readonly budgetMinutesPerRule: number;
}

export const DEFAULT_POLICY: Policy = { mode: 'advisory', minRulesPerFunction: 1, scope: 'tagged' };
export const DEFAULT_BUDGET_MINUTES = 20;

/** The config `leadline init` writes, for the given languages and code-proof commit. */
export function defaultConfig(languages: readonly Language[], codeProofCommit: string): Config {
  const globs: Record<Language, readonly string[]> = {
    typescript: ['src/domain/**/*.ts'],
    java: ['src/main/java/**/domain/**/*.java'],
    python: ['src/**/domain/**/*.py'],
  };
  const domain: Partial<Record<Language, readonly string[]>> = {};
  for (const language of languages) {
    domain[language] = globs[language];
  }
  return {
    schemaVersion: CONFIG_SCHEMA_VERSION,
    features: ['features/**/*.feature'],
    domain,
    codeProof: { commit: codeProofCommit },
    policy: DEFAULT_POLICY,
    budgetMinutesPerRule: DEFAULT_BUDGET_MINUTES,
  };
}

export function encodeConfig(config: Config): JsonObject {
  const domain: Record<string, Json> = {};
  for (const language of LANGUAGES) {
    const globs = config.domain[language];
    if (globs !== undefined) {
      domain[language] = globs;
    }
  }
  return {
    schemaVersion: config.schemaVersion,
    features: config.features,
    domain,
    codeProof: { commit: config.codeProof.commit },
    policy: { mode: config.policy.mode, minRulesPerFunction: config.policy.minRulesPerFunction, scope: config.policy.scope },
    budgetMinutesPerRule: config.budgetMinutesPerRule,
  };
}

function decodeDomain(value: JsonObject): { domain: Partial<Record<Language, readonly string[]>>; errors: readonly string[] } {
  const r = reader(value, 'domain');
  r.onlyKeys(LANGUAGES);
  const domain: Partial<Record<Language, readonly string[]>> = {};
  for (const language of LANGUAGES) {
    if (language in value) {
      const globs = r.stringArray(language);
      if (globs !== undefined) {
        domain[language] = globs;
      }
    }
  }
  if (r.errors.length === 0 && Object.keys(domain).length === 0) {
    r.errors.push('domain: must list globs for at least one of: typescript, java, python');
  }
  return { domain, errors: r.errors };
}

function decodePolicy(value: JsonObject | undefined): { policy: Policy; errors: readonly string[] } {
  if (value === undefined) {
    return { policy: DEFAULT_POLICY, errors: [] };
  }
  const r = reader(value, 'policy');
  r.onlyKeys(['mode', 'minRulesPerFunction', 'scope']);
  const mode = 'mode' in value ? r.oneOf('mode', MODES) : DEFAULT_POLICY.mode;
  const minRulesPerFunction = 'minRulesPerFunction' in value ? r.integer('minRulesPerFunction', 1) : DEFAULT_POLICY.minRulesPerFunction;
  const scope = 'scope' in value ? r.oneOf('scope', SCOPES) : DEFAULT_POLICY.scope;
  return {
    policy: { mode: mode ?? DEFAULT_POLICY.mode, minRulesPerFunction: minRulesPerFunction ?? 1, scope: scope ?? DEFAULT_POLICY.scope },
    errors: r.errors,
  };
}

/** Decodes and validates `leadline.json`. */
export function decodeConfig(value: unknown): Result<Config, readonly string[]> {
  if (!isObject(value)) {
    return err(['config must be a JSON object']);
  }
  const r = reader(value, '');
  r.onlyKeys(['$schema', 'schemaVersion', 'features', 'domain', 'codeProof', 'policy', 'budgetMinutesPerRule']);
  if (value['schemaVersion'] !== CONFIG_SCHEMA_VERSION) {
    r.errors.push(`schemaVersion: must be ${CONFIG_SCHEMA_VERSION}`);
  }
  const features = r.stringArray('features');
  const domainValue = r.object('domain');
  const codeProofValue = r.object('codeProof');
  const domain = domainValue === undefined ? undefined : decodeDomain(domainValue);
  let commit: string | undefined;
  if (codeProofValue !== undefined) {
    const cp = reader(codeProofValue, 'codeProof');
    cp.onlyKeys(['commit']);
    commit = cp.string('commit');
    r.errors.push(...cp.errors);
  }
  const policy = decodePolicy(r.optionalObject('policy'));
  const budget = 'budgetMinutesPerRule' in value ? r.integer('budgetMinutesPerRule', 1) : DEFAULT_BUDGET_MINUTES;
  const errors = [...r.errors, ...(domain?.errors ?? []), ...policy.errors];
  if (errors.length > 0 || features === undefined || domain === undefined || commit === undefined || budget === undefined) {
    return err(errors);
  }
  return ok({
    schemaVersion: CONFIG_SCHEMA_VERSION,
    features,
    domain: domain.domain,
    codeProof: { commit },
    policy: policy.policy,
    budgetMinutesPerRule: budget,
  });
}
