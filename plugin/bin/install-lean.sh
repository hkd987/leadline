#!/usr/bin/env bash
# Installs elan and the Lean toolchain Breeze pins, then pre-builds Breeze's Lean package so the first
# proof does not wait for it. Usage: install-lean.sh <breeze-dir>   (the folder holding bin/ and lean/)
# Safe to re-run. Falls back to the toolchain's GitHub release when release.lean-lang.org is unreachable,
# as in sandboxes that only allow github.com.
set -euo pipefail
breeze="${1:?usage: install-lean.sh <breeze-dir>}"
toolchain_file="$breeze/lean/lean-toolchain"
[[ -f "$toolchain_file" ]] || { echo "install-lean: $toolchain_file not found; pass the Breeze folder of a code-proof checkout" >&2; exit 2; }
toolchain=$(tr -d '[:space:]' < "$toolchain_file")   # such as leanprover/lean4:v4.35.0
version=${toolchain##*:v}
export PATH="$HOME/.elan/bin:$PATH"

if ! command -v elan >/dev/null; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
  sh /tmp/elan-init.sh -y --default-toolchain none --no-modify-path
fi

if ! elan toolchain list | grep -qx "$toolchain"; then
  if ! elan toolchain install "$toolchain" 2>/dev/null; then
    echo "install-lean: elan could not download $toolchain; fetching the GitHub release instead" >&2
    dir="$HOME/.elan/leadline-toolchains/lean-$version-linux"
    mkdir -p "$(dirname "$dir")"
    url="https://github.com/leanprover/lean4/releases/download/v$version/lean-$version-linux.tar.zst"
    if command -v zstd >/dev/null; then
      curl -sSfL "$url" | zstd -d | tar -x -C "$(dirname "$dir")"
    elif python3 -c 'import zstandard' 2>/dev/null; then
      curl -sSfL "$url" | python3 -c "import sys,tarfile,zstandard; tarfile.open(fileobj=zstandard.ZstdDecompressor().stream_reader(sys.stdin.buffer), mode='r|').extractall('$(dirname "$dir")', filter='tar')"
    else
      echo "install-lean: unpacking the release needs zstd or the Python zstandard package (pip install zstandard)" >&2
      exit 1
    fi
    elan toolchain link "$toolchain" "$dir"
  fi
fi

(cd "$breeze/lean" && lake build)
echo "install-lean: $toolchain ready; Breeze's Lean package is built. Add $HOME/.elan/bin to PATH."
