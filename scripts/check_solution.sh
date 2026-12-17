#!/usr/bin/env bash
# Compile Solution.lean and check that its five theorems (the statements of Challenge.lean) depend
# only on the axioms propext, Classical.choice and Quot.sound: in particular not on sorryAx.
# See notes/BLUEPRINT.md, node X6. Run `lake build` first.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
theorems=(
  GLChallenge.isVortexProfile_exists_unique
  GLChallenge.IsVortexProfile.pos_and_vortex_ne_zero
  GLChallenge.exists_solution_of_orthogonal
  GLChallenge.exists_solution
  GLChallenge.exists_eq_of_linearizedOp_eq_zero
)

{ cat Solution.lean
  echo
  for t in "${theorems[@]}"; do echo "#print axioms $t"; done
} > "$tmp/SolutionAxioms.lean"
if ! lake env lean "$tmp/SolutionAxioms.lean" > "$tmp/out.log" 2>&1; then
  cat "$tmp/out.log"
  echo "::error::Solution.lean does not compile"
  exit 1
fi

status=0
if grep -qE "declaration uses .sorry." "$tmp/out.log"; then
  grep -E "declaration uses .sorry." "$tmp/out.log"
  echo "::error::Solution.lean uses sorry"
  status=1
fi
for t in "${theorems[@]}"; do
  line=$(grep -F "'$t' " "$tmp/out.log" || true)
  case "$line" in
    *"does not depend on any axioms"*)
      echo "OK: $t does not depend on any axioms" ;;
    *"depends on axioms: ["*"]"*)
      axioms=${line#*[}
      axioms=${axioms%]*}
      bad=$(tr ',' '\n' <<< "$axioms" | sed 's/^ *//; s/ *$//' |
        grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
      if [ -n "$bad" ]; then
        echo "::error::$t depends on non-standard axioms: $(echo $bad)"
        status=1
      else
        echo "OK: $t depends on axioms: [$axioms]"
      fi ;;
    *)
      cat "$tmp/out.log"
      echo "::error::no axiom report for $t"
      status=1 ;;
  esac
done
exit $status
