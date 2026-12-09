#!/usr/bin/env bash
# Check that a built solution's theorem depends on one of the CB-graph theorems that conclude
# eventual stability (`SystemCBGraph` or `IndexedCBGraph`: `eventuallyStable`,
# `eventuallyStableExcept`, `eventuallyStable_chains`, `eventuallyStable_tolerates`). Walks the
# constants the theorem uses, through the solution's own modules and LeanBatfishLib, and prints
# the chain of declarations that leads to the first such theorem found. Whether the CB-graph
# is the argument, and not only mentioned, is left to the hand review.
# Usage: ./uses-cbgraph.sh <trial> <policy> <k> <Name>
set -euo pipefail
cd "$(dirname "$0")"
trial=$1
policy=$2
k=$3
name=$4
Policy="$(tr "[:lower:]" "[:upper:]" <<< "${policy:0:1}")${policy:1}"
challenge=experiments/fattree/spec/$policy/Challenges/K$k/$name.lean
thm=$(sed -nE 's/^theorem ([A-Za-z_0-9]+).*/\1/p' "$challenge" | head -1)
f=$(mktemp -d)/UsesCBGraph.lean
cat > "$f" <<EOF
import experiments.fattree.runs.$trial.Solution
import LeanBatfishLib
import Lean
open Lean Elab Command

/-- The CB-graph theorems that conclude eventual stability. -/
def cbTargets : List Name :=
  [\`LeanBatfish.Theory.SystemCBGraph.eventuallyStable,
   \`LeanBatfish.Theory.SystemCBGraph.eventuallyStableExcept,
   \`LeanBatfish.Theory.SystemCBGraph.eventuallyStable_chains,
   \`LeanBatfish.Theory.IndexedCBGraph.eventuallyStable,
   \`LeanBatfish.Theory.IndexedCBGraph.eventuallyStableExcept,
   \`LeanBatfish.Theory.IndexedCBGraph.eventuallyStable_chains,
   \`LeanBatfish.Theory.IndexedCBGraph.eventuallyStable_tolerates]

/-- Constants worth descending into: those of the solution's modules and of LeanBatfishLib
(the models and the definitions cannot use a CB-graph, and the models are huge terms). -/
def descend (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    (\`experiments.fattree.runs).isPrefixOf m || (\`LeanBatfishLib).isPrefixOf m

#eval show CommandElabM Unit from do
  let env ← getEnv
  let root := \`FatTree.$Policy.K$k.$thm
  for t in cbTargets do
    unless env.contains t do
      logError m!"the library has no {t}"
  let mut parent : Std.HashMap Name Name := {}
  let mut seen : NameSet := NameSet.empty.insert root
  let mut queue : Array Name := #[root]
  let mut i := 0
  let mut found : Option Name := none
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    if cbTargets.contains n then
      found := some n
      break
    if n != root && !descend env n then
      continue
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet.toList do
        unless seen.contains m do
          seen := seen.insert m
          parent := parent.insert m n
          queue := queue.push m
  match found with
  | some t =>
    let mut chain : List Name := [t]
    let mut cur := t
    while cur != root do
      cur := parent[cur]!
      chain := cur :: chain
    logInfo m!"CBGRAPH-FOUND {t}\nthrough: {chain}"
  | none =>
    logInfo m!"CBGRAPH-NOT-FOUND among {seen.size} constants"
EOF
out=$(lake env lean "$f" 2>&1) || { echo "$out"; echo "REJECTED: uses-cbgraph.sh could not elaborate its check"; exit 1; }
echo "$out"
if grep -q 'CBGRAPH-FOUND' <<<"$out"; then
  echo "the proof uses a CB-graph"
else
  echo "REJECTED: the proof does not use a CB-graph theorem (SystemCBGraph or IndexedCBGraph)"
  exit 1
fi
