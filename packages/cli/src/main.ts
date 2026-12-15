import { parseArgs } from './args.ts';
import type { Invocation } from './args.ts';
import type { ExitCode } from './commands.ts';
import { COMMANDS, EXIT } from './commands.ts';
import type { Deps } from './deps.ts';
import { helpText } from './help.ts';
import { init } from './run/init.ts';
import { lint } from './run/lint.ts';
import { plan } from './run/plan.ts';
import { record } from './run/record.ts';
import { status } from './run/status.ts';
import { verify } from './run/verify.ts';

export const VERSION = '0.0.0';

type Handler = (inv: Invocation, deps: Deps) => Promise<ExitCode>;

const HANDLERS: Readonly<Record<string, Handler>> = { init, plan, record, verify, status, lint };

const unknown: Handler = (inv, deps) => {
  deps.output.err(`"leadline ${inv.command.name}" has no handler.`);
  return Promise.resolve(EXIT.usage);
};

/** The handler for a command; every command in COMMANDS has one. */
export const handlerFor = (name: string): Handler => HANDLERS[name] ?? unknown;

/** Runs one CLI invocation and returns its exit code. */
export async function main(argv: readonly string[], deps: Deps): Promise<ExitCode> {
  const parsed = parseArgs(argv, COMMANDS);
  if (!parsed.ok) {
    deps.output.err(parsed.error);
    return EXIT.usage;
  }
  const p = parsed.value;
  switch (p.kind) {
    case 'help':
      deps.output.out(helpText(COMMANDS, p.command));
      return EXIT.pass;
    case 'version':
      deps.output.out(VERSION);
      return EXIT.pass;
    case 'run':
      return handlerFor(p.command.name)(p, deps);
  }
}
