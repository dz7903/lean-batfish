#!/usr/bin/env bash
# Check that a built solution's theorem depends on the SMT solver's
# axiom `Crush.crushSorry`, that is, that some step of the proof was discharged by `crush` (the
# audit forbids naming the axiom). Prints the theorem's axioms.
# Usage: ./uses-solver.sh <trial> <policy> <k> <Name>
set -euo pipefail
cd "$(dirname "$0")"
trial=$1
policy=$2
k=$3
name=$4
Policy="$(tr "[:lower:]" "[:upper:]" <<< "${policy:0:1}")${policy:1}"
challenge=experiments/fattree/spec/$policy/Challenges/K$k/$name.lean
thm=$(sed -nE 's/^theorem ([A-Za-z_0-9]+).*/\1/p' "$challenge" | head -1)
f=$(mktemp -d)/Axioms.lean
printf 'import experiments.fattree.runs.%s.Solution\n#print axioms FatTree.%s.K%s.%s\n' \
  "$trial" "$Policy" "$k" "$thm" > "$f"
out=$(lake env lean "$f" 2>&1)
grep -v '_native.native_decide.ax_' <<<"$out" | tr -s ' \n' ' '; echo
if grep -q 'Crush.crushSorry' <<<"$out"; then
  echo "the proof uses the SMT solver"
else
  echo "REJECTED: the proof does not use the SMT solver (no Crush.crushSorry among its axioms)"
  exit 1
fi
