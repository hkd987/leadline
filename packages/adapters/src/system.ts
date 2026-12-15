import { createHash } from 'node:crypto';
import type { Clock, Hasher, Output } from '@leadline/ports';

export const nodeHasher: Hasher = {
  sha256: (text) => `sha256:${createHash('sha256').update(text, 'utf8').digest('hex')}`,
};

export const systemClock: Clock = {
  now: () => new Date().toISOString(),
};

export function streamOutput(stdout: NodeJS.WritableStream, stderr: NodeJS.WritableStream): Output {
  return {
    out: (text) => {
      stdout.write(text.endsWith('\n') ? text : `${text}\n`);
    },
    err: (text) => {
      stderr.write(text.endsWith('\n') ? text : `${text}\n`);
    },
  };
}
