#!/usr/bin/env bash
# Check GLSolvability/Statements/ against the frozen Challenge.lean, and check that importing the
# library leaves Challenge.lean's definitions and statements unchanged (as Solution.lean needs).
# See scripts/StatementFingerprint.lean and notes/BLUEPRINT.md, chapter S. Run `lake build` first.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
frag=scripts/StatementFingerprint.lean
# The fragment's body: everything after its header and its `@[expose] public section` line.
body() { sed '1,/^@\[expose\] public section$/d' "$frag"; }

# 1. Challenge.lean as it is.
{ cat Challenge.lean; body
  echo '#eval GLStatementCheck.fingerprint "challenge-normalized" `GLChallenge false true'
  echo '#eval GLStatementCheck.fingerprint "challenge-exact" `GLChallenge false false'
} > "$tmp/ChallengeSide.lean"
# 2. The library's copies.
{ echo 'import GLSolvability'
  body
  echo '#eval GLStatementCheck.fingerprint "library-normalized" `GLSolvability true true'
} > "$tmp/LibrarySide.lean"
# 3. Challenge.lean with the library imported, as at the start of Solution.lean.
grep -qx 'public import Mathlib' Challenge.lean ||
  { echo "::error::Challenge.lean has no 'public import Mathlib' line"; exit 1; }
{ sed 's/^public import Mathlib$/public import Mathlib\npublic import GLSolvability/' Challenge.lean
  body
  echo '#eval GLStatementCheck.fingerprint "solution-exact" `GLChallenge false false'
} > "$tmp/SolutionSide.lean"

for side in Challenge Library Solution; do
  if ! GL_FINGERPRINT_DIR="$tmp" lake env lean "$tmp/${side}Side.lean" \
      > "$tmp/$side.log" 2>&1; then
    cat "$tmp/$side.log"
    echo "::error::could not compute the $side fingerprint"
    exit 1
  fi
done

status=0
if diff -u "$tmp/challenge-normalized.txt" "$tmp/library-normalized.txt" > "$tmp/copies.diff"; then
  n=$(wc -l < "$tmp/library-normalized.txt")
  echo "OK: GLSolvability/Statements/ matches Challenge.lean ($n entries)"
else
  cat "$tmp/copies.diff"
  echo "::error::GLSolvability/Statements/ does not match Challenge.lean (diff above)"
  status=1
fi
if diff -u "$tmp/challenge-exact.txt" "$tmp/solution-exact.txt" > "$tmp/solution.diff"; then
  echo "OK: importing GLSolvability leaves Challenge.lean's definitions and statements unchanged"
else
  cat "$tmp/solution.diff"
  echo "::error::importing GLSolvability changes Challenge.lean's terms (diff above)"
  status=1
fi
exit $status
