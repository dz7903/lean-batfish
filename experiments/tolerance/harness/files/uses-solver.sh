#!/usr/bin/env bash
# Check that a built solution's theorems depend on the SMT solver's axiom `Crush.crushSorry`,
# that is, that some step of the proof was discharged by `crush` (the audit forbids naming the
# axiom). Prints the axioms of both theorems; the lower bound (`tolerates`) must use the
# solver.
# Usage: ./uses-solver.sh <trial> <assignment> <k>
set -euo pipefail
cd "$(dirname "$0")"
trial=$1
assignment=$2
k=$3
Assignment="$(tr "[:lower:]" "[:upper:]" <<< "${assignment:0:1}")${assignment:1}"
d=$(mktemp -d)
for thm in tolerates not_more; do
  printf 'import experiments.tolerance.runs.%s.Solution\n#print axioms Tolerance.%s.K%s.%s\n' \
    "$trial" "$Assignment" "$k" "$thm" > "$d/$thm.lean"
  lake env lean "$d/$thm.lean" > "$d/$thm.out" 2>&1 || true
  grep -v '_native.native_decide.ax_' "$d/$thm.out" | tr -s ' \n' ' '; echo
done
if grep -q 'Crush.crushSorry' "$d/tolerates.out"; then
  echo "the proof uses the SMT solver"
else
  echo "REJECTED: the proof does not use the SMT solver (no Crush.crushSorry among the axioms of tolerates)"
  exit 1
fi
