import type { Language } from '@leadline/core';
import { CONFIG_FILE, LANGUAGES, LEADLINE_DIR, defaultConfig, encodeConfig } from '@leadline/core';
import type { Invocation } from '../args.ts';
import type { ExitCode } from '../commands.ts';
import { CODE_PROOF_COMMIT, EXIT } from '../commands.ts';
import type { Deps } from '../deps.ts';
import { json } from '../report.ts';

const README = `${LEADLINE_DIR}/README.md`;

const README_TEXT = `# .leadline

Evidence for the rules in this repository's feature files that are tagged \`@proves:<function>\`.
Each \`evidence/<function>/<rule-id>/\` folder holds one \`entry.json\` and the Breeze run it was
recorded from: the Lean file, the frozen spec ledger, the report and any counterexample replay.

Do not edit these files by hand. \`leadline record\` writes them; \`leadline verify\` checks that
every rule has fresh evidence and re-checks the proofs with Lean.

A rule recorded as proved is a rule proved on model (Breeze): it holds on Breeze's model of the
function under the rule's \`Assumes:\` lines. It says nothing about I/O, adapters or the deployed
system.
`;

function parseLanguages(list: string): readonly Language[] | undefined {
  const names = list.split(',').map((n) => n.trim());
  const found = names.map((n) => LANGUAGES.find((l) => l === n));
  return found.every((l) => l !== undefined) ? [...new Set(found)] : undefined;
}

export async function init(inv: Invocation, deps: Deps): Promise<ExitCode> {
  const list = inv.flags.get('languages') ?? 'typescript';
  const languages = parseLanguages(list);
  if (languages === undefined) {
    deps.output.err(`--languages takes a comma-separated list of ${LANGUAGES.join(', ')}; got "${list}".`);
    return EXIT.usage;
  }
  const commit = inv.flags.get('code-proof-commit') ?? CODE_PROOF_COMMIT;
  if (!/^[0-9a-f]{40}$/u.test(commit)) {
    deps.output.err(`--code-proof-commit needs a full 40-character commit sha; got "${commit}".`);
    return EXIT.usage;
  }
  const fs = deps.fileSystem(deps.cwd);
  if (!inv.flags.has('force') && (await fs.exists(CONFIG_FILE))) {
    deps.output.err(`${CONFIG_FILE} already exists. Pass --force to overwrite it.`);
    return EXIT.usage;
  }
  const written = await fs.writeText(CONFIG_FILE, `${json(encodeConfig(defaultConfig(languages, commit)))}\n`);
  const readme = written.ok && !(await fs.exists(README)) ? await fs.writeText(README, README_TEXT) : written;
  if (!readme.ok) {
    deps.output.err(`Cannot write ${readme.error.path}: ${readme.error.message}`);
    return EXIT.usage;
  }
  deps.output.out(
    [
      `Wrote ${CONFIG_FILE} for ${languages.join(', ')} and ${README}.`,
      'Next: tag a Gherkin Rule with @proves:<function> and @pattern:<pattern>, then run "leadline lint" and "leadline plan".',
    ].join('\n'),
  );
  return EXIT.pass;
}
