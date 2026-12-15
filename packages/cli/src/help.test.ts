import { readFileSync } from 'node:fs';
import { describe, expect, it } from 'vitest';
import { COMMANDS } from './commands.ts';
import { helpText, referenceMarkdown } from './help.ts';

describe('help', () => {
  it('lists every command', () => {
    const text = helpText(COMMANDS);
    for (const c of COMMANDS) {
      expect(text).toContain(`  ${c.name}`);
    }
    expect(text).toContain('Exit codes: 0 pass, 1 failed check, 2 usage or config error.');
  });

  it('shows a command with its flags', () => {
    const record = COMMANDS.find((c) => c.name === 'record');
    expect(helpText(COMMANDS, record)).toMatch(/^Usage: leadline record <breeze-run-dir> \[flags\]\n\nValidate one Breeze run/u);
    expect(helpText(COMMANDS, record)).toContain('  --rule <symbol#rule-id>');
  });

  it('omits the flags section for a command without flags', () => {
    expect(helpText([], { name: 'x', args: [], summary: 'Does x.', flags: [] })).not.toContain('Flags:');
    expect(helpText([], { name: 'x', args: [], summary: 'Does x.', flags: [] })).toBe('Usage: leadline x\n\nDoes x.');
    expect(referenceMarkdown([{ name: 'x', args: [], summary: 'Does x.', flags: [] }])).toContain('## `leadline x`\n\nDoes x.\n');
  });

  it('keeps docs/cli.md in step with the command definitions (regenerate with `pnpm gen:docs`)', () => {
    const doc = readFileSync(new URL('../../../docs/cli.md', import.meta.url), 'utf8');
    expect(doc).toBe(referenceMarkdown(COMMANDS));
  });
});
