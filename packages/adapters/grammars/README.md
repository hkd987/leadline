# Vendored tree-sitter grammars

WebAssembly builds of the official grammars, copied unmodified from their npm packages
(see docs/adr/0003-tree-sitter-wasm.md). Each is MIT-licensed; the license files sit beside them.

| File | Package | Version | sha256 |
| --- | --- | --- | --- |
| `tree-sitter-typescript.wasm` | tree-sitter-typescript | 0.23.2 | `778025db5a8be0e70f8ccc3671e486dfeddd048c25d9e8a70c26de2e1bf6f97d` |
| `tree-sitter-java.wasm` | tree-sitter-java | 0.23.5 | `4fdeac4ca6ca089f06c6f7e562abcac1733cd465728cc7031ebb73c2019122c4` |
| `tree-sitter-python.wasm` | tree-sitter-python | 0.25.0 | `16108b50df4ee9a30168794252ab55e7c93bfc5765d7fa0aa3e335752c515f47` |

To upgrade one: install the package with `--ignore-scripts`, copy its `.wasm` file and `LICENSE` here,
and update this table. The adapter tests pin parse results, so a grammar change that alters hashing
fails a test.
