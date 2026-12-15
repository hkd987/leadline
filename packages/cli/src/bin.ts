#!/usr/bin/env node
// Entry point: wires the real adapters into main. Covered by the end-to-end tests that run the bundle.
import { streamOutput } from '@leadline/adapters';
import { main } from './main.ts';

const code = await main(process.argv.slice(2), { output: streamOutput(process.stdout, process.stderr) });
process.exitCode = code;
