#!/usr/bin/env bash
# Write the reference proof of a network (reference/) as a solution folder,
# harness/build/ref-<assignment>-K<k>/, with the module names of a trial's folder. Used by
# selfcheck.sh to confirm that grading accepts a correct solution; never given to agents. As any
# solution's own code, the copied modules are interpreted, not compiled.
# Usage: harness/refsolution.sh light|heavy 4|12|20
set -euo pipefail
assignment=$1
k=$2
Assignment="$(tr "[:lower:]" "[:upper:]" <<< "${assignment:0:1}")${assignment:1}"
here=$(cd "$(dirname "$0")" && pwd)
ref=$here/../reference
rename="s/experiments\\.tolerance\\.reference\\.$assignment\\.K$k\\./experiments.tolerance.runs.trial./g;
  s/experiments\\.tolerance\\.reference\\./experiments.tolerance.runs.trial./g"
out=$here/build/ref-$assignment-K$k
rm -rf "$out"
mkdir -p "$out"
for f in "$ref"/Lemmas.lean "$ref"/Flow.lean "$ref"/Proof.lean "$ref"/Table.lean \
    "$ref/$assignment/K$k"/*.lean; do
  base=$(basename "$f")
  # The reference's top module becomes `Ref`, so that `Solution` can state the theorems.
  [ "$base" = FaultTolerance.lean ] && base=Ref.lean
  perl -pe "$rename" "$f" > "$out/$base"
done
# The challenge's definition and statements, given by the reference's.
challenge=$here/../spec/$assignment/Challenges/K$k/FaultTolerance.lean
ns=Tolerance.$Assignment.K$k.Reference
{ echo "import experiments.tolerance.runs.trial.Ref"
  perl -0 -pe "s/def tolerance : Nat := sorry/def tolerance : Nat := $ns.tolerance/;
    s/(theorem tolerates[^\n]*)\n  sorry/\$1\n  exact $ns.tolerates/;
    s/(theorem not_more[^\n]*)\n  sorry/\$1\n  exact $ns.not_more/" "$challenge"
} > "$out/Solution.lean"
grep -q "$ns.tolerates" "$out/Solution.lean" && grep -q "$ns.not_more" "$out/Solution.lean"
! grep -q sorry "$out/Solution.lean"
echo "$out"
