import type { Entry } from './model.ts';

/** A valid proved entry for tests. */
export function sampleEntry(overrides: Partial<Entry> = {}): Entry {
  return {
    schemaVersion: 1,
    symbol: 'calculateFee',
    language: 'typescript',
    file: 'src/domain/fee.ts',
    ruleId: 'fee-never-negative-never-exceeds-cap',
    rule: 'Fee is never negative and never exceeds the cap',
    pattern: 'bounds',
    sourceHash: 'sha256:aa',
    ruleHash: 'sha256:bb',
    result: 'proved',
    outcome: 'no bug found in the encoding',
    lane: 'breeze',
    theorem: 'calculateFee_ok',
    codeProofCommit: '9cbd5975b9fc52908368241c27036e5a1c44b74c',
    leanToolchain: 'leanprover/lean4:v4.24.0',
    evidencePath: '.leadline/evidence/calculateFee/fee-never-negative-never-exceeds-cap',
    recordedAt: '2026-12-15T00:00:00Z',
    ...overrides,
  };
}
