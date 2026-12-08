#!/usr/bin/env bash
# Write the symbolic reference proofs for the fat tree with k pods (reference-c/) as a solution
# folder for each property, harness/build/refc-K<k>-<Name>/, with the module names of a trial's
# folder. Used by selfcheck.sh to confirm that grading accepts a correct solution; never given
# to agents. As any solution's own code, the copied modules are interpreted, not compiled.
# Usage: harness/refsolution-c.sh 4|12|20
set -euo pipefail
k=$1
here=$(cd "$(dirname "$0")" && pwd)
ref=$here/../reference-c
rename="s/experiments\\.fattree\\.«reference-c»\\.K$k\\./experiments.fattree.runs.trial./g;
  s/experiments\\.fattree\\.«reference-c»\\./experiments.fattree.runs.trial./g"
for name in Reach ReachDespiteFailures; do
  out=$here/build/refc-K$k-$name
  rm -rf "$out"
  mkdir -p "$out"
  for f in "$ref"/Lemmas.lean "$ref"/Proof.lean "$ref"/Table.lean "$ref"/K$k/*.lean; do
    base=$(basename "$f")
    # The reference's top module becomes `Ref`, so that `Solution` can state the theorem.
    [ "$base" = Reach.lean ] && base=Ref.lean
    perl -pe "$rename" "$f" > "$out/$base"
  done
  # The challenge's statement, proved by the reference's theorem.
  challenge=$here/../spec/Challenges/K$k/$name.lean
  thm=$(sed -nE 's/^theorem ([A-Za-z_0-9]+).*/\1/p' "$challenge" | head -1)
  { echo "import experiments.fattree.runs.trial.Ref"
    perl -pe "s/^  sorry\$/  first\n  | exact FatTree.K$k.ReferenceC.$thm\n  | exact FatTree.K$k.ReferenceC.$thm F hF hk/" "$challenge"
  } > "$out/Solution.lean"
  grep -q "ReferenceC.$thm" "$out/Solution.lean"
  echo "$out"
done
