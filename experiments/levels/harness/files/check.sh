#!/usr/bin/env bash
# Check a solution the way it is graded: the audit of RULES.md, then `comparator`, which compares the
# solution's theorem with the challenge's and checks the proof in the kernel.
# Usage: ./check.sh
set -euo pipefail
cd "$(dirname "$0")"
[ -f solution/Solution.lean ] || { echo "no solution/Solution.lean"; exit 2; }
thm=$(sed -nE 's/^theorem ([A-Za-z_0-9]+).*/\1/p' spec/Challenge.lean | head -1)
./audit.sh solution
cfg=$(mktemp)
cat > "$cfg" <<EOT
{"challenge_module": "spec.Challenge",
 "solution_module": "solution.Solution",
 "theorem_names": ["Company.$thm"],
 "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
 "permit_native_decide": true}
EOT
lake env comparator "$cfg"
