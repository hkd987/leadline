# 2. Toolchain

Date: 2026-12-15 · Status: accepted

## Decision

- **TypeScript in an Nx monorepo with pnpm** (decided in the spec). No Nx Cloud.
- **TypeScript 6.0**, not 7.0: typescript-eslint supports TypeScript up to 6.0 at the time of writing.
  Strict mode with `noUncheckedIndexedAccess`, `exactOptionalPropertyTypes` and `erasableSyntaxOnly`.
- **No build step for development.** Sources import each other as `.ts` files and Node 22.18+ runs
  them directly (type stripping). Only the CLI is bundled, with esbuild, into `dist/leadline.mjs`
  for npm, the GitHub Action and the Claude Code plugin.
- **Vitest** with v8 coverage at 100% lines, branches, functions and statements per package;
  **fast-check** for property tests that mirror the rule catalog.
- **ESLint** with typescript-eslint `strictTypeChecked` and `stylisticTypeChecked`.
- **Layering** is declared once in `architecture.json`. ESLint's `no-restricted-imports` is generated
  from it per layer, and `tools/check-architecture.ts` checks the Nx project graph and each package's
  declared dependencies against it.

## Why not `@nx/enforce-module-boundaries`

It pulls in `@nx/js` and Babel, which roughly doubles install time on every CI run. The generated
`no-restricted-imports` rule plus the graph check enforce the same boundaries and also forbid Node
built-ins and third-party imports per layer, which the Nx rule does not do on its own.
