# Input

## Function under test

`export function defaultConfig(languages: readonly Language[], codeProofCommit: string): Config`
in `packages/core/src/config.ts` of the Leadline repository, revision `482abda` (file SHA-256
`897bd18f6859d2437681c7e96c142d84ad6e3dac95c1b9c6bf3dfe3b6a13f5f9`), copied unchanged as
`config.ts`. "Passes validation" is `decodeConfig` on the JSON object `encodeConfig` writes, both
in the same file; `decodeConfig` reads the object with `reader` and `isObject` from
`packages/core/src/json.ts` (SHA-256
`7fa9d6b1afc9b632f2da937c7be8b150828a69755f05318415a01e607abbc90d`), copied unchanged as
`json.ts`. The types `Language`, `Mode` and `Scope` and the lists `LANGUAGES` (`typescript`,
`java`, `python`), `MODES` (`advisory`, `enforced`) and `SCOPES` (`tagged`, `exported`) come from
`packages/core/src/model.ts`; `ok` and `err` from `packages/core/src/result.ts`. The repository
compiles with `exactOptionalPropertyTypes`.

```ts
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
```

The reader (`json.ts`):

```ts
export function reader(value: JsonObject, at: string): Reader {
  const errors: string[] = [];
  const here = (key: string): string => (at === '' ? key : `${at}.${key}`);
  /** Records an error for `key` when `valid` is false, and returns `valid`. */
  function check(key: string, valid: boolean, what: string): boolean {
    if (!valid) {
      errors.push(`${here(key)}: ${what}`);
    }
    return valid;
  }
  function optionalString(key: string): string | undefined {
    const v = value[key];
    return v === undefined ? undefined : check(key, typeof v === 'string' && v.length > 0, 'must be a non-empty string') ? (v as string) : undefined;
  }
  function optionalObject(key: string): JsonObject | undefined {
    const v = value[key];
    return v === undefined ? undefined : check(key, isObject(v), 'must be an object') ? (v as JsonObject) : undefined;
  }
  return {
    errors,
    optionalString,
    optionalObject,
    string: (key) => (check(key, key in value, 'is required') ? optionalString(key) : undefined),
    object: (key) => (check(key, key in value, 'is required') ? optionalObject(key) : undefined),
    oneOf: <T extends string>(key: string, allowed: readonly T[]): T | undefined => {
      const v = value[key];
      return check(key, (allowed as readonly unknown[]).includes(v), `must be one of: ${allowed.join(', ')}`) ? (v as T) : undefined;
    },
    integer: (key, min) => {
      const v = value[key];
      return check(key, typeof v === 'number' && Number.isInteger(v) && v >= min, `must be an integer of at least ${min}`) ? (v as number) : undefined;
    },
    optionalNumber: (key, min) => {
      const v = value[key];
      return v === undefined
        ? undefined
        : check(key, typeof v === 'number' && Number.isFinite(v) && v >= min, `must be a number of at least ${min}`)
          ? (v as number)
          : undefined;
    },
    stringArray: (key) => {
      const v = value[key];
      const valid = Array.isArray(v) && v.length > 0 && v.every((s) => typeof s === 'string' && s.length > 0);
      return check(key, valid, 'must be a non-empty list of non-empty strings') ? (v as readonly string[]) : undefined;
    },
    onlyKeys: (allowed) => {
      for (const key of Object.keys(value).sort()) {
        if (!allowed.includes(key)) {
          errors.push(`${here(key)}: is not a known field`);
        }
      }
    },
  };
}
```

## The rule (Leadline, `features/core/config.feature`)

```gherkin
@proves:defaultConfig @pattern:total
Rule: The default config for any languages passes validation
  Assumes: at least one language is given, and each is typescript, java or python
  Assumes: the code-proof commit is a non-empty string
```

Pattern `total`: on every input the Assumes admit, the function's result is accepted; here, the
config it returns passes `decodeConfig`'s validation.

## Informal specification, one sentence at a time

1. Doc comment of `defaultConfig`: it is the config `leadline init` writes, for the given
   languages and code-proof commit.
2. Doc comment of `decodeConfig`: it decodes and validates `leadline.json`.
3. Rule: the default config for any languages passes validation.
4. Assumes: at least one language is given, and each is typescript, java or python.
5. Assumes: the code-proof commit is a non-empty string.

## Tests (the rule's scenario, `features/step_definitions/config.steps.ts`)

The scenario builds the config with `defaultConfig`, encodes it, passes it through
`JSON.parse(JSON.stringify(…))`, decodes it, and asserts `decoded.ok === true`.

| scenario | config |
|---|---|
| a Java project | `defaultConfig(["java"], "cfc4616")` |

## Inputs and outputs

- Input: a list of languages and a code-proof commit.
- Output: a `Config`; the rule looks at `decodeConfig(encodeConfig(config))`, `ok(…)` or
  `err(messages)`.

## What the source leaves unspecified

- An empty list of languages: the type allows it; the config then names no language, which
  `decodeConfig` rejects (an Assumes of the rule).
- An empty commit: the type allows it; `decodeConfig` rejects it (an Assumes of the rule).
- A language outside `LANGUAGES` (possible only outside the type, for example from a cast): the
  loop adds a key holding `undefined`, which `encodeConfig` drops.
