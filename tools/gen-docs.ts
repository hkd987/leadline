// Regenerates docs/cli.md from the CLI's command definitions.
import { writeFileSync } from 'node:fs';
import { COMMANDS, referenceMarkdown } from '../packages/cli/src/index.ts';

writeFileSync(new URL('../docs/cli.md', import.meta.url), referenceMarkdown(COMMANDS));
