import type { Output } from '@leadline/ports';
import { parseArgs } from './args.ts';
import type { ExitCode } from './commands.ts';
import { COMMANDS, EXIT } from './commands.ts';
import { helpText } from './help.ts';

export const VERSION = '0.0.0';

export interface Deps {
  readonly output: Output;
}

/** Runs one CLI invocation and returns its exit code. */
export function main(argv: readonly string[], deps: Deps): Promise<ExitCode> {
  const parsed = parseArgs(argv, COMMANDS);
  if (!parsed.ok) {
    deps.output.err(parsed.error);
    return Promise.resolve(EXIT.usage);
  }
  const p = parsed.value;
  switch (p.kind) {
    case 'help':
      deps.output.out(helpText(COMMANDS, p.command));
      return Promise.resolve(EXIT.pass);
    case 'version':
      deps.output.out(VERSION);
      return Promise.resolve(EXIT.pass);
    case 'run':
      deps.output.err(`"leadline ${p.command.name}" is not implemented yet.`);
      return Promise.resolve(EXIT.usage);
  }
}
