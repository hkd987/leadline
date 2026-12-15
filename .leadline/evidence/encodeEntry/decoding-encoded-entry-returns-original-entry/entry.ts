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
