import { execFile } from 'node:child_process';

export interface RunOptions {
  readonly cwd: string;
  readonly timeoutMs: number;
  readonly env?: Readonly<Record<string, string>>;
}

export type RunResult =
  | { readonly kind: 'exited'; readonly code: number; readonly stdout: string; readonly stderr: string }
  | { readonly kind: 'failed'; readonly reason: string; readonly stdout: string; readonly stderr: string };

export type Runner = (command: string, args: readonly string[], options: RunOptions) => Promise<RunResult>;

/** Runs a program without a shell. Never rejects: spawn failures, signals and timeouts become `failed`. */
export const runProcess: Runner = (command, args, options) =>
  new Promise((done) => {
    execFile(
      command,
      [...args],
      {
        cwd: options.cwd,
        timeout: options.timeoutMs,
        maxBuffer: 64 * 1024 * 1024,
        env: { ...process.env, ...options.env },
      },
      (error, stdout, stderr) => {
        if (error === null) {
          done({ kind: 'exited', code: 0, stdout, stderr });
          return;
        }
        if (typeof error.code === 'number') {
          done({ kind: 'exited', code: error.code, stdout, stderr });
          return;
        }
        const reason = error.killed ? `timed out after ${options.timeoutMs} ms` : error.code === 'ENOENT' ? `${command} is not installed` : error.message;
        done({ kind: 'failed', reason, stdout, stderr });
      },
    );
  });
