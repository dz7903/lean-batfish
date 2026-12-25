#!/usr/bin/env bash
# Check a solution the way it is graded: the audit of RULES.md, then `comparator`, which
# compares the solution's theorem with the challenge's and checks the proof in the kernel.
# Usage: ./check.sh <trial> <policy> <k> <Name>      e.g. ./check.sh trial tenants 4 AllDestinations
set -euo pipefail
cd "$(dirname "$0")"
trial=$1
policy=$2
k=$3
name=$4
Policy="$(tr "[:lower:]" "[:upper:]" <<< "${policy:0:1}")${policy:1}"
dir=experiments/fattree/runs/$trial
challenge=experiments/fattree/spec/$policy/Challenges/K$k/$name.lean
[ -f "$challenge" ] || { echo "no challenge $challenge"; exit 2; }
[ -f "$dir/Solution.lean" ] || { echo "no $dir/Solution.lean"; exit 2; }
thm=$(sed -nE 's/^theorem ([A-Za-z_0-9]+).*/\1/p' "$challenge" | head -1)
# What the group's rules require besides comparator: a CB-graph (cbgraph=1: groups B and C), a
# symbolic proof that uses the SMT solver (symbolic=1: group C).
cbgraph=0
symbolic=0

./audit.sh "$dir"

cfg=$(mktemp)
cat > "$cfg" <<EOF
{
  "challenge_module": "experiments.fattree.spec.$policy.Challenges.K$k.$name",
  "solution_module": "experiments.fattree.runs.$trial.Solution",
  "theorem_names": ["FatTree.$Policy.K$k.$thm"],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "permit_native_decide": true
}
EOF
if [ $symbolic = 1 ]; then
  # comparator builds the solution in a landrun sandbox that runs only Lean's toolchain; the
  # solution's `crush` calls must also run the SMT solvers.
  export COMPARATOR_LANDRUN=$PWD/landrun-solvers.sh
fi
lake env comparator "$cfg"
# Where the rules require a CB-graph, the theorem must depend on one.
if [ $cbgraph = 1 ]; then
  ./uses-cbgraph.sh "$trial" "$policy" "$k" "$name"
fi
# Where the rules require a symbolic proof, it must use the SMT solver.
if [ $symbolic = 1 ]; then
  ./uses-solver.sh "$trial" "$policy" "$k" "$name"
fi
