# Input

## Functions under test

`export function encodeEntry(entry: Entry): JsonObject` and
`export function decodeEntry(value: unknown): Result<Entry, readonly string[]>` in
`packages/core/src/entry.ts` of the Leadline repository, revision `3ab1817` (file SHA-256
`31c717ffac0e4310ff185de6a370c08316b1e29c52e83588d0ce185d2fbcccc7`), copied unchanged as
`entry.ts`. `decodeEntry` reads the object with `reader` and `isObject` from
`packages/core/src/json.ts` (SHA-256
`7fa9d6b1afc9b632f2da937c7be8b150828a69755f05318415a01e607abbc90d`), copied unchanged as
`json.ts`. The types `Entry`, `Counterexample` and `SignOff` and the lists `LANGUAGES`,
`PATTERNS`, `RESULTS` and `LANES` come from `packages/core/src/model.ts`; `ok` and `err` from
`packages/core/src/result.ts`.

```ts
import type { Json, JsonObject } from './json.ts';
import { isObject, reader } from './json.ts';
import type { Counterexample, Entry, SignOff } from './model.ts';
import { LANES, LANGUAGES, PATTERNS, RESULTS } from './model.ts';
import type { Result } from './result.ts';
import { err, ok } from './result.ts';

export const ENTRY_SCHEMA_VERSION = 1;

const ENTRY_KEYS = [
  'schemaVersion', 'symbol', 'language', 'file', 'ruleId', 'rule', 'pattern', 'sourceHash', 'ruleHash', 'result', 'outcome',
  'counterexample', 'lane', 'theorem', 'codeProofCommit', 'leanToolchain', 'evidencePath', 'recordedAt', 'durationSeconds', 'signOff',
] as const;

/** Encodes an entry as a JSON object with a fixed key order, so files diff cleanly. */
export function encodeEntry(entry: Entry): JsonObject {
  const { counterexample: cx, signOff } = entry;
  const out: Record<string, Json> = {
    schemaVersion: entry.schemaVersion,
    symbol: entry.symbol,
    language: entry.language,
    file: entry.file,
    ruleId: entry.ruleId,
    rule: entry.rule,
    pattern: entry.pattern,
    sourceHash: entry.sourceHash,
    ruleHash: entry.ruleHash,
    result: entry.result,
    outcome: entry.outcome,
  };
  if (cx !== undefined) {
    out['counterexample'] = cx.regressionTest === undefined ? { inputs: cx.inputs } : { inputs: cx.inputs, regressionTest: cx.regressionTest };
  }
  out['lane'] = entry.lane;
  if (entry.theorem !== undefined) {
    out['theorem'] = entry.theorem;
  }
  out['codeProofCommit'] = entry.codeProofCommit;
  out['leanToolchain'] = entry.leanToolchain;
  out['evidencePath'] = entry.evidencePath;
  out['recordedAt'] = entry.recordedAt;
  if (entry.durationSeconds !== undefined) {
    out['durationSeconds'] = entry.durationSeconds;
  }
  if (signOff !== undefined) {
    out['signOff'] = signOff.note === undefined ? { reviewer: signOff.reviewer } : { reviewer: signOff.reviewer, note: signOff.note };
  }
  return out;
}

function decodeCounterexample(value: JsonObject): Result<Counterexample, readonly string[]> {
  const r = reader(value, 'counterexample');
  r.onlyKeys(['inputs', 'regressionTest']);
  const inputs = r.string('inputs');
  const regressionTest = r.optionalString('regressionTest');
  if (inputs === undefined || r.errors.length > 0) {
    return err(r.errors);
  }
  return ok(regressionTest === undefined ? { inputs } : { inputs, regressionTest });
}

function decodeSignOff(value: JsonObject): Result<SignOff, readonly string[]> {
  const r = reader(value, 'signOff');
  r.onlyKeys(['reviewer', 'note']);
  const reviewer = r.string('reviewer');
  const note = r.optionalString('note');
  if (reviewer === undefined || r.errors.length > 0) {
    return err(r.errors);
  }
  return ok(note === undefined ? { reviewer } : { reviewer, note });
}

/** Decodes and validates one `entry.json`. Decoding an encoded entry returns the original entry. */
export function decodeEntry(value: unknown): Result<Entry, readonly string[]> {
  if (!isObject(value)) {
    return err(['entry must be a JSON object']);
  }
  const version = value['schemaVersion'];
  if (typeof version === 'number' && version > ENTRY_SCHEMA_VERSION) {
    return err([`schemaVersion ${version} is newer than this Leadline supports (${ENTRY_SCHEMA_VERSION}); upgrade Leadline`]);
  }
  const r = reader(value, '');
  r.onlyKeys(ENTRY_KEYS);
  if (version !== ENTRY_SCHEMA_VERSION) {
    r.errors.push(`schemaVersion: must be ${ENTRY_SCHEMA_VERSION}`);
  }
  const fields = {
    symbol: r.string('symbol'),
    language: r.oneOf('language', LANGUAGES),
    file: r.string('file'),
    ruleId: r.string('ruleId'),
    rule: r.string('rule'),
    pattern: r.oneOf('pattern', PATTERNS),
    sourceHash: r.string('sourceHash'),
    ruleHash: r.string('ruleHash'),
    result: r.oneOf('result', RESULTS),
    outcome: r.string('outcome'),
    lane: r.oneOf('lane', LANES),
    theorem: r.optionalString('theorem'),
    codeProofCommit: r.string('codeProofCommit'),
    leanToolchain: r.string('leanToolchain'),
    evidencePath: r.string('evidencePath'),
    recordedAt: r.string('recordedAt'),
    durationSeconds: r.optionalNumber('durationSeconds', 0),
  };
  const cxValue = r.optionalObject('counterexample');
  const signOffValue = r.optionalObject('signOff');
  const counterexample = cxValue === undefined ? undefined : decodeCounterexample(cxValue);
  const signOff = signOffValue === undefined ? undefined : decodeSignOff(signOffValue);
  const errors = [
    ...r.errors,
    ...(counterexample?.ok === false ? counterexample.error : []),
    ...(signOff?.ok === false ? signOff.error : []),
  ];
  const { symbol, language, file, ruleId, rule, pattern, sourceHash, ruleHash, result, outcome, lane } = fields;
  const { codeProofCommit, leanToolchain, evidencePath, recordedAt } = fields;
  if (
    errors.length > 0 || symbol === undefined || language === undefined || file === undefined || ruleId === undefined ||
    rule === undefined || pattern === undefined || sourceHash === undefined || ruleHash === undefined || result === undefined ||
    outcome === undefined || lane === undefined || codeProofCommit === undefined || leanToolchain === undefined ||
    evidencePath === undefined || recordedAt === undefined
  ) {
    return err(errors);
  }
  return ok({
    schemaVersion: ENTRY_SCHEMA_VERSION,
    symbol, language, file, ruleId, rule, pattern, sourceHash, ruleHash, result, outcome,
    ...(counterexample?.ok === true ? { counterexample: counterexample.value } : {}),
    lane,
    ...(fields.theorem === undefined ? {} : { theorem: fields.theorem }),
    codeProofCommit, leanToolchain, evidencePath, recordedAt,
    ...(fields.durationSeconds === undefined ? {} : { durationSeconds: fields.durationSeconds }),
    ...(signOff?.ok === true ? { signOff: signOff.value } : {}),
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

## The rule (Leadline, `features/core/entries.feature`)

```gherkin
@proves:encodeEntry @proves:decodeEntry @pattern:round-trip
Rule: Decoding an encoded entry returns the original entry
  Assumes: the entry is well formed: non-empty strings, a known language, pattern, result and lane, and schemaVersion 1
  Assumes: a duration, when present, is a finite number of at least 0
```

Pattern `round-trip`: decoding what the encoder produced gives back the original value.

## Informal specification, one sentence at a time

1. Doc comment of `encodeEntry`: it encodes an entry as a JSON object with a fixed key order.
2. Doc comment of `decodeEntry`: it decodes and validates one `entry.json`; decoding an encoded
   entry returns the original entry.
3. Rule: decoding an encoded entry returns the original entry.
4. Assumes: the entry is well formed: non-empty strings, a known language, pattern, result and
   lane, and `schemaVersion` 1.
5. Assumes: a duration, when present, is a finite number of at least 0. (Added in this run: the
   decoder rejects a negative or non-finite duration, which the encoder writes as given, so the
   rule does not hold without it.)

## Tests (the rule's scenarios, `features/step_definitions/core.steps.ts`)

Each scenario encodes the entry, passes it through `JSON.parse(JSON.stringify(…))`, decodes it,
and asserts that decoding succeeds and that `assert.deepEqual(decoded, entry)` holds.

| scenario | entry |
|---|---|
| a proved entry survives a write and a read | `sampleEntry("calculateFee", "proved")`: every required field, `theorem` present, no `counterexample`, `durationSeconds` or `signOff` |
| a refuted entry keeps its counterexample | `sampleEntry("slot", "refuted")` with `counterexample: { inputs: "slot('n2')" }` |

## Inputs and outputs

- Input: one `Entry` (`encodeEntry`); the object it returns (`decodeEntry`).
- Output: `ok(entry)` or `err(messages)`.

## What the source leaves unspecified

- Whether `durationSeconds` may be negative or non-finite: the type is `number`; the decoder
  accepts only finite numbers of at least 0 (now an Assumes of the rule).
- The error messages: only whether decoding fails matters to the rule.
