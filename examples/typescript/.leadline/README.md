# .leadline

Evidence for the rules in this repository's feature files that are tagged `@proves:<function>`.
Each `evidence/<function>/<rule-id>/` folder holds one `entry.json` and the Breeze run it was
recorded from: the Lean file, the frozen spec ledger, the report and any counterexample replay.

Do not edit these files by hand. `leadline record` writes them; `leadline verify` checks that
every rule has fresh evidence and re-checks the proofs with Lean.

A rule recorded as proved is a rule proved on model (Breeze): it holds on Breeze's model of the
function under the rule's `Assumes:` lines. It says nothing about I/O, adapters or the deployed
system.
