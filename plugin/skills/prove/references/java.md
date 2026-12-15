# Encoding Java for Breeze

Breeze's recipes cover Python, C and Rust. This page adds Java, in the same form. Every recipe still
needs a `LEDGER.md` row with its class and evidence. Java's `int` and `long` wrap silently, which is the
most common source of real bugs in this lane: encode the width.

| Java | Recipe | Conditions to establish |
|---|---|---|
| `int`, `long` arithmetic | width-correct `BV` operations (`BV.add 32`, `BV.mul 64`, ...), or unbounded `Int` with a range `ASSERT` per operation | Unbounded `Int` alone is `over` only if `pre` rules out overflow; otherwise the source wraps where the encoding does not |
| `Math.addExact` and friends | unbounded `Int` plus range `ASSERT` that faults like `ArithmeticException` | the fault means the same failure for the rule |
| `/`, `%` on `int` and `long` | `Idioms.truncDivI32` (and the 64-bit guard) | zero divisor faults (`ArithmeticException`); `MIN / -1` wraps in Java rather than faulting: model the wrap |
| `boolean` | `0` / `1` | short-circuit `&&`, `||` keep their order |
| `enum` | integer tags | one tag per constant, listed in the ledger |
| `int[]`, `long[]` | global array plus length global | `ArrayIndexOutOfBoundsException` becomes an out-of-range fault |
| `List<Integer>` | array plus length | `null` elements and unboxing `NullPointerException` modelled or excluded in `pre` |
| records and value classes of numbers | one global or local per component | `equals` and identity are not observable to the rule |
| `for`, enhanced `for`, streams | explicit `WHILE` | stream laziness, short-circuiting (`anyMatch`, `findFirst`) and order kept |
| `Optional` | tag and value pair | `get()` on empty faults like `NoSuchElementException` |
| `throw`, checked exceptions | `FAIL`, or a flag tested after the call | state changes before the throw kept |
| `BigDecimal`, `BigInteger` | `BigInteger` is unbounded `Int`; `BigDecimal` is scaled integers when the scale is fixed | rounding modes modelled explicitly, otherwise `divergent` |
| `String`, collections of objects, `LocalDate`, I/O | havoc with an evidenced frame, or `divergent` | Leadline's lint warns on clock and randomness reads |

Overloads: tag the rule with the signature, such as `@proves:Fees.calculateFee(long,int)`; parameter
types are written as in the source, without spaces.

## Native comparison and replay

- **Difftests.** Write `difftest/Driver.java` with a `main` that calls the unchanged source and prints
  one result per input. Compile it with the run's copy of the source for a dependency-free domain
  class (`leadline verify` swaps in the live file), or against the project's classes under
  `$LEADLINE_REPO` (`javac -cp <build output>`).
- **Replay.** Breeze's replay tool does not run Java. Write `Replay.java` in the run folder, with a
  `main` that calls the original method with the witness and exits `42` when the rule is broken and
  `0` when it holds (`System.exit`). `leadline verify` compiles every `.java` file in the evidence folder
  with `javac` and runs `java Replay`, so copy the domain class next to it, unchanged, or make
  `Replay.java` self-contained. Record the replay command and its exit code in `REPORT.md` under
  "Native replay".
