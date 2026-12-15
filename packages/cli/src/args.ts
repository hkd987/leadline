import type { Result } from '@leadline/core';
import { err, ok } from '@leadline/core';
import type { CommandDef } from './commands.ts';

export interface Invocation {
  readonly command: CommandDef;
  readonly positionals: readonly string[];
  /** Flag values; boolean flags map to 'true'. */
  readonly flags: ReadonlyMap<string, string>;
}

export type Parsed = { readonly kind: 'help'; readonly command?: CommandDef } | { readonly kind: 'version' } | ({ readonly kind: 'run' } & Invocation);

/** Parses `leadline <command> [args] [--flag value | --flag=value | --boolean]`. */
export function parseArgs(argv: readonly string[], commands: readonly CommandDef[]): Result<Parsed, string> {
  const [first, ...rest] = argv;
  if (first === undefined || first === '--help' || first === '-h' || first === 'help') {
    const topic = first === 'help' ? commands.find((c) => c.name === rest[0]) : undefined;
    return ok(topic === undefined ? { kind: 'help' } : { kind: 'help', command: topic });
  }
  if (first === '--version' || first === '-v') {
    return ok({ kind: 'version' });
  }
  const command = commands.find((c) => c.name === first);
  if (command === undefined) {
    return err(`Unknown command "${first}". Run "leadline --help" for the list.`);
  }
  const positionals: string[] = [];
  const flags = new Map<string, string>();
  const queue = [...rest];
  for (let arg = queue.shift(); arg !== undefined; arg = queue.shift()) {
    if (arg === '--help' || arg === '-h') {
      return ok({ kind: 'help', command });
    }
    if (!arg.startsWith('--')) {
      positionals.push(arg);
      continue;
    }
    const eq = arg.indexOf('=');
    const name = arg.slice(2, eq === -1 ? undefined : eq);
    const def = command.flags.find((f) => f.name === name);
    if (def === undefined) {
      return err(`Unknown flag --${name} for "leadline ${command.name}".`);
    }
    if (def.value === undefined) {
      if (eq !== -1) {
        return err(`Flag --${name} takes no value.`);
      }
      flags.set(name, 'true');
      continue;
    }
    const value = eq === -1 ? queue[0] : arg.slice(eq + 1);
    if (value === undefined || value === '' || (eq === -1 && value.startsWith('--'))) {
      return err(`Flag --${name} needs a value ${def.value}.`);
    }
    if (eq === -1) {
      queue.shift();
    }
    flags.set(name, value);
  }
  if (positionals.length !== command.args.length) {
    const expected = command.args.length === 0 ? 'no arguments' : command.args.join(' ');
    return err(`"leadline ${command.name}" takes ${expected}; got ${positionals.length === 0 ? 'none' : positionals.join(' ')}.`);
  }
  return ok({ kind: 'run', command, positionals, flags });
}
