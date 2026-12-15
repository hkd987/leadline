# Proofs that are fast to check

A proof is checked again long after it is written: by every `leadline verify` that does not find it in
this machine's cache, and by CI on every pull request that changes it or moves the code-proof pin. A
proof that takes minutes to check costs those minutes each time. Aim for a check under a minute, and
time `breeze_check.py` on the final file before recording it.

What made checks slow in Leadline's own proofs, and what fixed them:

- **Generic search over a long body is the slow part.** A loop such as
  `iterate 120 (first | wp_if h | wp_call ... | wp_step)` tries every tactic at every step. A tactic
  that fails still builds its diagnostic (the "wrong head" and "why stuck" messages of the `wp_*`
  tactics), and those diagnostics dominate the time. One round-trip proof written this way ran for
  over 13 minutes and 11 GB before it was stopped; restructured as below, it checks in 25 seconds.
- **Cut the body into steps.** Prove a lemma for each straight-line stretch of the program, state what
  it leaves behind as a named predicate (for example `def Encoded (g) (τ) : Prop := ...`, one equation
  per variable), and chain the lemmas with `WpD.seq`. Each lemma is small and is compiled once.
- **Take the branch you know.** When a fact decides an `if`, use `wp_if_core h` with that fact instead
  of `try wp_if h`, and use the targeted step lemmas where the goal's shape is known: `WpD.seq_assoc`,
  `WpD.skip_seq`, `WpD.ite_false_seq`, `WpD.lcall_returning`. `lean/LHL/WP/WPHelpers.lean` in the
  pinned code-proof lists them.
- **Name the `simp` lemmas.** `simp only [...]` with the definitions a goal needs, not `simp` over the
  whole state.
- **Split cases late.** `rcases` into the few branches that differ near the end of the body, instead of
  at the top, where every branch carries the whole remaining program.

Budget compiles for this: restructuring a slow proof usually takes two or three compiles, far fewer
than a slow proof spends in one failed attempt.
