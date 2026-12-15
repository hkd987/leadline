# Examples

One small project per language, each with a `leadline.json`, domain code and a feature file whose
rules are tagged `@proves`. Run any command from an example's folder, for example:

```sh
cd examples/typescript
node ../../packages/cli/src/bin.ts plan     # or `leadline plan` with the plugin's CLI
```

| Example | Rules | Evidence |
| --- | --- | --- |
| [typescript](typescript) | `calculateFee` bounds, `splitEvenly` conservation | none yet: `leadline plan` lists both |
| [java](java) | `Fees.calculateFee` bounds, `Fees.lateFee(int)` monotonic, two bounds rules on the `Fees.lateFee(int,int)` overload | none yet. "The capped late fee is never negative" is false: `daysLate * 50` overflows `int` past 42,949,672 days. Breeze finds it when the encoding keeps Java's 32-bit width (see the plugin's `references/java.md`) |
| [python](python) | `max3` bounds, `slot` total | real: both rules recorded from code-proof's own example runs. `leadline verify` re-checks the `max3` proof with Lean, re-checks the `slot` refutation and replays its counterexample, then fails on it, as it should |

The Python sources and evidence come unmodified from
[code-proof](https://github.com/facebookresearch/code-proof)'s Breeze examples at the commit
`leadline.json` pins, under the Apache License 2.0. `leadline lint` warns that `slot` reads
`hash`: Python salts string hashes per process, so the function is not pure, and Breeze models
`hash` as an arbitrary integer for that reason.
