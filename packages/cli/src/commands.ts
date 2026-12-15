/** Command definitions. The CLI reference in docs/cli.md is generated from these, so it cannot drift. */
export interface FlagDef {
  readonly name: string;
  /** Placeholder for the flag's value; absent for a boolean flag. */
  readonly value?: string;
  readonly description: string;
}

export interface CommandDef {
  readonly name: string;
  /** Positional arguments, such as `<breeze-run-dir>`. */
  readonly args: readonly string[];
  readonly summary: string;
  readonly flags: readonly FlagDef[];
}

const JSON_FLAG: FlagDef = { name: 'json', description: 'Print machine-readable JSON instead of text.' };
const CONFIG_FLAG: FlagDef = { name: 'config', value: '<file>', description: 'Config file to use (default: leadline.json).' };
const CODE_PROOF_FLAG: FlagDef = {
  name: 'code-proof',
  value: '<dir>',
  description:
    'code-proof checkout or installed skill at the pinned commit (default: $LEADLINE_CODE_PROOF, .leadline/code-proof, ~/.claude/skills/code-proof or ~/.agents/skills/code-proof).',
};

/** The code-proof commit Leadline is tested with; `init` pins it. */
export const CODE_PROOF_COMMIT = 'cfc4616452dbd273e2a14286441f40b89d174c9f';

export const COMMANDS: readonly CommandDef[] = [
  {
    name: 'init',
    args: [],
    summary: 'Write leadline.json and the .leadline/ folder.',
    flags: [
      { name: 'languages', value: '<list>', description: 'Comma-separated languages: typescript, java, python (default: typescript).' },
      { name: 'code-proof-commit', value: '<sha>', description: 'code-proof commit to pin (default: the commit Leadline is tested with).' },
      { name: 'force', description: 'Overwrite an existing config file.' },
    ],
  },
  {
    name: 'plan',
    args: [],
    summary: 'List rule and function pairs that are new, stale or missing evidence.',
    flags: [{ name: 'since', value: '<ref>', description: 'Only pairs whose rule or source changed since this git ref.' }, JSON_FLAG, CONFIG_FLAG],
  },
  {
    name: 'record',
    args: ['<breeze-run-dir>'],
    summary: 'Validate one Breeze run and copy its evidence, with hashes, into the manifest.',
    flags: [
      { name: 'rule', value: '<symbol#rule-id>', description: 'The rule the run is for (default: read from the run folder name).' },
      { name: 'duration', value: '<seconds>', description: 'Wall-clock time the proof attempt took, for cost reporting.' },
      { name: 'regression-test', value: '<path>', description: 'Regression test written for a counterexample.' },
      CODE_PROOF_FLAG,
      {
        name: 'any-code-proof',
        description: 'Record even when the code-proof copy is not at the pinned commit; the entry names the commit it was at, or "unknown".',
      },
      JSON_FLAG,
      CONFIG_FLAG,
    ],
  },
  {
    name: 'verify',
    args: [],
    summary: 'Check the manifest is complete and fresh and re-check the evidence; exit 1 on failure.',
    flags: [
      { name: 'changed-since', value: '<ref>', description: 'Re-check only evidence changed since this git ref; hashes are checked for all.' },
      { name: 'no-recheck', description: 'Check hashes only; skip Lean, the proof checker and replays. The report says so.' },
      { name: 'jobs', value: '<n>', description: 'Proof checks to run at once (default: the number of CPU cores).' },
      {
        name: 'no-cache',
        description:
          'Run every proof check, even one that passed on this machine before with the same files, code-proof commit and Lean toolchain.',
      },
      CODE_PROOF_FLAG,
      JSON_FLAG,
      CONFIG_FLAG,
    ],
  },
  {
    name: 'status',
    args: [],
    summary: 'Summarize rules, evidence and states for people, or as JSON for dashboards.',
    flags: [JSON_FLAG, CONFIG_FLAG],
  },
  {
    name: 'lint',
    args: [],
    summary: 'Check feature files and tagged functions: patterns, Assumes: lines, async, adapters and I/O.',
    flags: [JSON_FLAG, CONFIG_FLAG],
  },
];

/** Exit codes are stable and documented. */
export const EXIT = { pass: 0, fail: 1, usage: 2 } as const;
export type ExitCode = (typeof EXIT)[keyof typeof EXIT];
