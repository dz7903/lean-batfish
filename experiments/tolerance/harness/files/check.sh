#!/usr/bin/env bash
# Check a solution the way it is graded: the audit of RULES.md; `comparator`, which checks that
# the solution defines `tolerance`, states the challenge's two theorems about it and proves
# them in the kernel; and that `tolerance` is a number Lean computes (`value.sh`).
# Usage: ./check.sh <trial> <assignment> <k>      e.g. ./check.sh trial light 4
set -euo pipefail
cd "$(dirname "$0")"
trial=$1
assignment=$2
k=$3
Assignment="$(tr "[:lower:]" "[:upper:]" <<< "${assignment:0:1}")${assignment:1}"
dir=experiments/tolerance/runs/$trial
challenge=experiments/tolerance/spec/$assignment/Challenges/K$k/FaultTolerance.lean
[ -f "$challenge" ] || { echo "no challenge $challenge"; exit 2; }
[ -f "$dir/Solution.lean" ] || { echo "no $dir/Solution.lean"; exit 2; }
ns=Tolerance.$Assignment.K$k

./audit.sh "$dir"

cfg=$(mktemp)
cat > "$cfg" <<EOT
{
  "challenge_module": "experiments.tolerance.spec.$assignment.Challenges.K$k.FaultTolerance",
  "solution_module": "experiments.tolerance.runs.$trial.Solution",
  "theorem_names": ["$ns.tolerates", "$ns.not_more"],
  "definition_names": ["$ns.tolerance"],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "permit_native_decide": true
}
EOT
lake env comparator "$cfg"
./value.sh "$trial" "$assignment" "$k"
# Where the rules require a symbolic proof (1), it must use the SMT solver.
symbolic=0
if [ $symbolic = 1 ]; then
  ./uses-solver.sh "$trial" "$assignment" "$k"
fi
