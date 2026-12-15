#!/usr/bin/env bash
# Fetches code-proof at the commit leadline.json pins, into .leadline/code-proof (or the folder given).
# Usage: fetch-code-proof.sh [config-file] [target-dir]
# The copy is unmodified: Leadline re-checks evidence with code-proof's own checker and Lean package.
set -euo pipefail
config="${1:-leadline.json}"
target="${2:-$(dirname "$config")/.leadline/code-proof}"
commit=$(python3 -c "import json,sys; print(json.load(open(sys.argv[1]))['codeProof']['commit'])" "$config")
if [[ -e "$target/.git" ]] && [[ "$(git -C "$target" rev-parse HEAD)" == "$commit" ]]; then
  echo "fetch-code-proof: $target is already at $commit"
  exit 0
fi
rm -rf "$target"
git init -q "$target"
git -C "$target" remote add origin https://github.com/facebookresearch/code-proof
git -C "$target" fetch -q --depth 1 origin "$commit"
git -C "$target" checkout -q FETCH_HEAD
echo "fetch-code-proof: code-proof $commit in $target"
