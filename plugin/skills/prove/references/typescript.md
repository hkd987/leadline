# Encoding TypeScript for Breeze

Breeze's recipes (`references/translation.md` in the code-proof skill) cover Python, C and Rust. This
page adds TypeScript, in the same form: the source construct, the while-language recipe, and what the
ledger must establish. Every recipe still needs a `LEDGER.md` row with its class (`exact`, `over`,
`under`, `divergent`) and evidence.

| TypeScript | Recipe | Conditions to establish |
|---|---|---|
| `number` used as an integer | unbounded `Int` | An `Assumes:` line or the type's use limits values to safe integers (`Number.isSafeInteger`); otherwise arithmetic near `2^53` rounds in the source but not in the encoding. Record that range in `pre` and the ledger |
| `number` used as a fraction | no exact recipe | Scale to integers only when the source does (cents, basis points); otherwise the construct is `divergent` |
| `bigint` | unbounded `Int` | exact, with `/` and `%` per the row below |
| `a / b` on integers followed by `Math.floor` | `Idioms.pyFloorDiv` | `b = 0` gives `Infinity` or `NaN` in the source, not a fault: model it or exclude it in `pre` |
| `Math.trunc(a / b)`, `bigint` `/` | truncating division (`Idioms.truncDiv`) | the sign of the remainder follows the dividend, as in C |
| `a % b` | truncating remainder | not Euclidean: `-7 % 2` is `-1` in TypeScript, `1` in the while language |
| `boolean` | `0` / `1`, tested with `!=? 0` | short-circuit `&&` and `||` keep their order (`&&?`, `||?`) |
| string-literal unions and enums (`'pass' \| 'warn'`) | integer tags | one tag per member, listed in the ledger; `pre` limits inputs to the tags |
| `readonly T[]`, `T[]` | global array plus length global | `xs.length` reads the length global; out-of-range reads give `undefined` in the source, a fault in the encoding: model `undefined` or prove the index in range |
| `for`, `for...of`, `while` | explicit `WHILE` with a counter | `break` and `continue` become guard flags with `WHEN` |
| `.map`, `.filter`, `.reduce`, `.some`, `.every` | explicit loops | callbacks inlined; laziness and early exit (`.some`, `.every`, `.find`) kept |
| `Math.max`, `Math.min`, `Math.abs` | conditional branches | `Math.max()` with no arguments is `-Infinity`: exclude empty input or model it |
| object literals and records of numbers | one global or local per field | identity and mutation are not observable to the rule |
| `switch` with `never` exhaustiveness | `IF` chain over tags | the default branch is unreachable only when `pre` limits the tags |
| `throw` | `FAIL` | `try`/`catch` becomes a flag tested after the call |
| `Map`, `Set`, strings, `Date`, `JSON` | havoc of the result plus an evidenced frame, or `divergent` | Leadline's lint already warns on clock and randomness reads in tagged functions |
| `async`, `Promise` | not supported in v1 | `leadline lint` flags async functions; prove a synchronous core instead |

## Native comparison and replay

- **Difftests.** Write the driver as `difftest/driver.ts` and run it with `node difftest/driver.ts`
  (Node 22.18 and later run TypeScript directly). It imports the unchanged source from the repository
  root in `LEADLINE_REPO`, which `difftest/run.sh` sets from `git rev-parse --show-toplevel`, so the
  driver still runs once `leadline record` has moved the folder under `.leadline/evidence/`. It
  prints one result per input, in the format `bin/difftest-compare` expects. Leadline's own
  evidence for `evaluatePolicy` (`.leadline/evidence/evaluatePolicy/`) is a worked example.
- **Replay.** Breeze's replay tool runs Python, C and Rust only. For a TypeScript counterexample, write
  `replay.ts` in the run folder: it calls the original function with the witness and exits `42` when
  the rule is broken, `0` when it holds. `leadline verify` re-runs it with Node from a scratch copy of
  the evidence folder, with the project's root folder in `LEADLINE_REPO`. Import the unchanged source
  copy in the run folder when the function has no imports of its own; otherwise import the original
  through `LEADLINE_REPO`, falling back to the working folder when you run it by hand from the root:

  ```ts
  // replay.ts — exits 42 when the bug shows, 0 otherwise
  import { resolve } from 'node:path';
  const root = process.env['LEADLINE_REPO'] ?? process.cwd();
  const { calculateFee } = await import(resolve(root, 'src/domain/fees.ts'));
  const fee = calculateFee(-1);
  process.exit(fee < 0 ? 42 : 0);
  ```

  Breeze's report must still say how the counterexample was replayed. Until code-proof's replay tool
  runs TypeScript, write the replay command and its exit code in `REPORT.md` under "Native replay".
