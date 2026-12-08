#!/usr/bin/env bash
# Write the computed reference proofs of R and RF for the fat tree with k pods under the policy
# `guarded` (reference/) as a solution folder, harness/build/ref-K<k>/, with the module names of
# a trial's folder. Used by
# selfcheck.sh to confirm that grading accepts a correct solution; never given to agents.
# Usage: harness/refsolution.sh 4|12|20|40
set -euo pipefail
k=$1
here=$(cd "$(dirname "$0")" && pwd)
ref=$here/../reference
out=$here/build/ref-K$k
rm -rf "$out"
mkdir -p "$out"
rename='s/experiments\.fattree\.reference\.Reach\./experiments.fattree.runs.trial./g'
for m in Defs Lemmas Proof; do
  perl -pe "$rename" "$ref/Reach/$m.lean" > "$out/$m.lean"
done
# The workspaces have no LeanBatfishLib/Methods; the reference brings its own copy of the block
# sets it uses, as a solution module (interpreted, like any solution's own code).
cp "$here/../../../LeanBatfishLib/Methods/BlockSets.lean" "$out/BlockSets.lean"
perl -0 -i -pe 's/^import LeanBatfishLib\n/import LeanBatfishLib\nimport experiments.fattree.runs.trial.BlockSets\n/m' "$out/Defs.lean"
grep -q '^import experiments.fattree.runs.trial.BlockSets$' "$out/Defs.lean"
# The challenges' theorems are in `FatTree.Guarded.K<k>`, the reference's in
# `FatTree.Guarded.K<k>.Reference`.
perl -pe "$rename; s/^namespace FatTree\.Guarded\.K$k\.Reference\$/namespace FatTree.Guarded.K$k/; s/^end FatTree\.Guarded\.K$k\.Reference\$/end FatTree.Guarded.K$k/" \
  "$ref/K$k/Reach.lean" > "$out/Solution.lean"
echo "$out"
