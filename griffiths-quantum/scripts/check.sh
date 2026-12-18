#!/usr/bin/env bash
# Usage: scripts/check.sh path/to/File.lean [more.lean ...]
# Compiles each Lean file against the project (Mathlib + already-built project
# modules). Prints diagnostics. Exit status 0 only if every file compiles with
# no errors and no `sorry`.
set -uo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
status=0
for f in "$@"; do
  abs="$(cd "$(dirname "$f")" && pwd)/$(basename "$f")"
  out="$(cd "$ROOT" && timeout 1200 lake env lean "$abs" 2>&1)"; rc=$?
  printf '%s\n' "$out" | grep -v "designed for use with the module system" | grep -v "consider adding \`module\`"
  if [ $rc -ne 0 ] || printf '%s' "$out" | grep -qE '(^|: )error'; then
    echo "CHECK FAILED ($f): errors (exit $rc)"; status=1; continue
  fi
  if printf '%s' "$out" | grep -q "declaration uses .sorry."; then
    echo "CHECK FAILED ($f): contains sorry"; status=1; continue
  fi
  echo "CHECK OK ($f)"
done
exit $status
