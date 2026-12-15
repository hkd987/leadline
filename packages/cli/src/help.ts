import type { CommandDef } from './commands.ts';

function usage(command: CommandDef): string {
  return ['leadline', command.name, ...command.args, ...(command.flags.length > 0 ? ['[flags]'] : [])].join(' ');
}

/** Help for all commands, or for one. */
export function helpText(commands: readonly CommandDef[], command?: CommandDef): string {
  if (command !== undefined) {
    const width = Math.max(...command.flags.map((f) => `--${f.name}${f.value === undefined ? '' : ` ${f.value}`}`.length));
    const flags = command.flags.map((f) => `  ${`--${f.name}${f.value === undefined ? '' : ` ${f.value}`}`.padEnd(width)}  ${f.description}`);
    return [`Usage: ${usage(command)}`, '', command.summary, ...(flags.length > 0 ? ['', 'Flags:', ...flags] : [])].join('\n');
  }
  const width = Math.max(...commands.map((c) => c.name.length));
  return [
    'Leadline: rule-level code proof for Cucumber projects.',
    '',
    'Usage: leadline <command> [flags]',
    '',
    'Commands:',
    ...commands.map((c) => `  ${c.name.padEnd(width)}  ${c.summary}`),
    '',
    'Exit codes: 0 pass, 1 failed check, 2 usage or config error.',
    'Run "leadline help <command>" for a command\'s flags.',
  ].join('\n');
}

/** The CLI reference page, generated from the command definitions. */
export function referenceMarkdown(commands: readonly CommandDef[]): string {
  const sections = commands.map((c) => {
    const flags = c.flags.map((f) => `| \`--${f.name}${f.value === undefined ? '' : ` ${f.value}`}\` | ${f.description} |`);
    return [
      `## \`${usage(c)}\``,
      '',
      c.summary,
      ...(flags.length > 0 ? ['', '| Flag | Meaning |', '| --- | --- |', ...flags] : []),
    ].join('\n');
  });
  return [
    '# CLI reference',
    '',
    '<!-- Generated from packages/cli/src/commands.ts by `pnpm gen:docs`. Do not edit by hand. -->',
    '',
    'Exit codes: `0` pass, `1` failed check, `2` usage or config error.',
    '',
    ...sections.flatMap((s) => [s, '']),
  ].join('\n');
}
