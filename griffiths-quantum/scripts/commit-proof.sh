#!/usr/bin/env bash
# Usage: scripts/commit-proof.sh [--pending] "commit message" file1 [file2 ...]
#
# Commit gate used after every completed Lean proof. Every .lean file listed
# must (1) contain no `sorry`, `admit`, `axiom` declarations or `native_decide`,
# and (2) compile cleanly. Only the listed files are committed; a lock
# serialises concurrent committers.
#
# With --pending (only for skeleton files that already contain proof
# obligations committed earlier): the file may still contain `sorry`, but it
# must compile without errors and contain strictly fewer `sorry`s than the
# committed version.
set -uo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO="$(cd "$ROOT" && git rev-parse --show-toplevel)"
PENDING=0
if [ "${1:-}" = "--pending" ]; then PENDING=1; shift; fi
if [ $# -lt 2 ]; then echo "usage: $0 [--pending] \"message\" file..." >&2; exit 2; fi
msg="$1"; shift
files=()
for f in "$@"; do
  if [ ! -e "$f" ]; then echo "REFUSED: no such file $f" >&2; exit 1; fi
  files+=("$(cd "$(dirname "$f")" && pwd)/$(basename "$f")")
done
for f in "${files[@]}"; do
  case "$f" in
    *.lean)
      if [ $PENDING -eq 1 ]; then
        rel="$(cd "$REPO" && realpath --relative-to="$REPO" "$f")"
        before="$(cd "$REPO" && git show "HEAD:$rel" 2>/dev/null | grep -cw sorry)"
        after="$(grep -cw sorry "$f")"
        if [ -z "$before" ] || [ "$after" -ge "$before" ]; then
          echo "REFUSED: --pending requires fewer sorries than HEAD ($before -> $after) in $f" >&2; exit 1
        fi
        if grep -nE '\badmit\b|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]|native_decide' "$f"; then
          echo "REFUSED: forbidden token in $f" >&2; exit 1
        fi
        out="$("$ROOT/scripts/check.sh" "$f")"; printf '%s\n' "$out"
        if printf '%s' "$out" | grep -q "errors (exit"; then echo "REFUSED: $f has errors" >&2; exit 1; fi
        continue
      fi
      if grep -nE '\bsorry\b|\badmit\b|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]|native_decide' "$f"; then
        echo "REFUSED: forbidden token (sorry/admit/axiom/native_decide) in $f" >&2; exit 1
      fi
      if ! "$ROOT/scripts/check.sh" "$f"; then
        echo "REFUSED: $f does not compile cleanly" >&2; exit 1
      fi
      ;;
  esac
done
cd "$REPO" || exit 1
(
  flock -w 600 9 || { echo "REFUSED: could not acquire git lock" >&2; exit 1; }
  git add -- "${files[@]}" && \
  git commit -q -m "$msg" -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01QBE3buAK7kqjqtMs5VkkY5" -- "${files[@]}" && \
  echo "COMMITTED: $(git log -1 --format='%h %s')"
) 9>"$REPO/.git/griffiths-commit.lock"
