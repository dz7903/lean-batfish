#!/usr/bin/env bash
# Check that a built solution's `tolerance` is a number Lean computes, and print it. The two
# theorems fix the number only if it is given: a definition by `Classical.choice` (the largest
# number of failed links the network tolerates, whichever it is) would state nothing, and
# `#eval` refuses it.
# Usage: ./value.sh <trial> <assignment> <k>
set -euo pipefail
cd "$(dirname "$0")"
trial=$1
assignment=$2
k=$3
Assignment="$(tr "[:lower:]" "[:upper:]" <<< "${assignment:0:1}")${assignment:1}"
f=$(mktemp -d)/Value.lean
printf 'import experiments.tolerance.runs.%s.Solution\n#eval Tolerance.%s.K%s.tolerance\n' \
  "$trial" "$Assignment" "$k" > "$f"
if out=$(lake env lean "$f" 2>&1) && grep -qxE '[0-9]+' <<<"$out"; then
  echo "tolerance = $out"
else
  echo "$out"
  echo "REJECTED: tolerance is not a number that Lean computes (#eval does not print it)"
  exit 1
fi
