#!/usr/bin/env node
// Entry point: wires the real adapters into main.
import { streamOutput } from '@leadline/adapters';
import { main } from './main.ts';
import { systemDeps } from './wiring.ts';

process.exitCode = await main(process.argv.slice(2), systemDeps(process.cwd(), process.env, streamOutput(process.stdout, process.stderr)));
