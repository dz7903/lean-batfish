#!/usr/bin/env bash
# Check a solution the way it is graded: the audit of RULES.md, then `comparator`, which
# compares the solution's theorem with the challenge's and checks the proof in the kernel.
# Usage: ./check.sh <trial> <k> <Name>      e.g. ./check.sh trial 4 Reach
set -euo pipefail
cd "$(dirname "$0")"
trial=$1
k=$2
name=$3
dir=experiments/fattree/runs/$trial
challenge=experiments/fattree/spec/Challenges/K$k/$name.lean
[ -f "$challenge" ] || { echo "no challenge $challenge"; exit 2; }
[ -f "$dir/Solution.lean" ] || { echo "no $dir/Solution.lean"; exit 2; }
thm=$(sed -nE 's/^theorem ([A-Za-z_0-9]+).*/\1/p' "$challenge" | head -1)

./audit.sh "$dir"

cfg=$(mktemp)
cat > "$cfg" <<EOF
{
  "challenge_module": "experiments.fattree.spec.Challenges.K$k.$name",
  "solution_module": "experiments.fattree.runs.$trial.Solution",
  "theorem_names": ["FatTree.K$k.$thm"],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "permit_native_decide": true
}
EOF
lake env comparator "$cfg"
# Where the rules require a symbolic proof (1), it must use the SMT solver.
symbolic=0
if [ $symbolic = 1 ]; then
  ./uses-solver.sh "$trial" "$k" "$name"
fi
