# 3. Tree-sitter through WebAssembly

Date: 2026-12-15 · Status: accepted

## Decision

Language adapters parse TypeScript, Java and Python with `web-tree-sitter` and the grammars' official
`.wasm` builds. The three grammar files are vendored in `packages/adapters/grammars/` with their
licenses, pinned to the grammar versions listed there.

## Why

The native `tree-sitter` bindings compile C++ on install, which is slow in CI and fails on machines
without a toolchain. The grammar npm packages are 6 to 39 MB each and also run native builds.
Vendoring three wasm files keeps installs small and needs no install scripts.

## Cost

Grammar upgrades are manual: replace the file and update the version in the grammars README.
