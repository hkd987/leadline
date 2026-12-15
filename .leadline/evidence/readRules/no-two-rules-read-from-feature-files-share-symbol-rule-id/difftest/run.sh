#!/usr/bin/env bash
# Native-run check for readRules: the encoding (Run.lean) against the
# TypeScript function (driver.ts, run by Node) on cases.txt. readRule is not
# encoded, so the driver first encodes each case with what the live readRule
# gives for each parsed rule (driver.ts --encode), and Run.lean runs the
# encoding on that. Exit 0: every input agreed; 1: some disagreed; 2: Node or
# Lean is missing, or some input failed to run (see bin/difftest-compare).
# Needs BREEZE, the Breeze folder of a code-proof checkout, and the repository
# (LEADLINE_REPO, else git's root).
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
breeze=${BREEZE:?set BREEZE to the breeze folder of a code-proof checkout}
root=${LEADLINE_REPO:-$(git -C "$here" rev-parse --show-toplevel)}
command -v node >/dev/null || { echo "difftest readRules: NOT RUN (no node)"; exit 2; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
LEADLINE_REPO=$root node "$here/driver.ts" "$here/cases.txt" > "$tmp/native" 2>"$tmp/err" \
  || { cat "$tmp/err"; exit 2; }
LEADLINE_REPO=$root node "$here/driver.ts" --encode "$here/cases.txt" > "$tmp/encoded" 2>"$tmp/err" \
  || { cat "$tmp/err"; exit 2; }
(cd "$breeze/lean" && DIFFTEST_CASES="$tmp/encoded" lake env lean "$here/Run.lean") > "$tmp/lean" || exit 2
grep -c 'post FAILS' "$tmp/lean" >/dev/null && { echo "difftest readRules: spec post fails on some case"; grep 'post FAILS' "$tmp/lean"; exit 1; }
sed 's/ | spec:.*//' "$tmp/lean" > "$tmp/lean.cmp"
total=$(grep -vc '^#' "$here/cases.txt")
"$breeze/bin/difftest-compare" readRules "$tmp/native" "$tmp/lean.cmp" "$total" \
  "native faults observable: thrown exceptions"
