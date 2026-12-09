#!/usr/bin/env bash
# Assemble the workspace of a group into harness/build/ws-<group>/, and its grading scripts and
# rules into harness/build/overlay-<group>/, from the committed state of the repository (HEAD),
# so that a workspace holds no uncommitted or git-ignored file.
#   group A: LeanBatfish, the specification (experiments/fattree/spec) and LeanBatfishLib/Lemmas,
#            the facts about the definitions. The protocol view of routing systems
#            (LeanBatfish/Theory/{Protocol,SystemProtocol} and their lemmas in
#            LeanBatfishLib/Lemmas/Theory/) is left out: no challenge uses it, and it exists for
#            the converges-before graphs.
#   group B: group A's, with the protocol view, plus LeanBatfishLib/CBGraph. Its rules require
#            the proof to conclude eventual stability from a CB-graph (RULES-b.md): grading
#            also runs uses-cbgraph.sh.
#   group C: group B's (the CB-graph required too), plus LeanBatfishLib/Smt and lean-crush
#            (external/lean-crush). Its rules also require a symbolic proof whose verification conditions the SMT solver discharges:
#            the audit also forbids the finite-list invariant, and grading permits and requires
#            the axiom of the trusted solver, Crush.crushSorry.
#   No group gets LeanBatfishLib/Methods; the lemmas' documentation no longer points to it.
# Usage: harness/workspace.sh A|B|C
set -euo pipefail
group=$1
case $group in A|B|C) ;; *) echo "the group must be A, B or C"; exit 2 ;; esac
here=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
out=$here/build/ws-$group
rm -rf "$out"
mkdir -p "$out/experiments/fattree/runs"

paths=(lean-toolchain LeanBatfish.lean LeanBatfish experiments/fattree/spec LeanBatfishLib/Lemmas)
case $group in
  B) paths+=(LeanBatfishLib/CBGraph) ;;
  C) paths+=(LeanBatfishLib/CBGraph LeanBatfishLib/Smt lake-manifest.json) ;;
esac
git -C "$root" archive HEAD "${paths[@]}" | tar -x -C "$out"
if [ "$group" = C ]; then
  # lean-crush, at the commit the repository pins (a submodule: not in `git archive`).
  crush=$root/external/lean-crush
  [ -e "$crush/.git" ] || { echo "run: git submodule update --init external/lean-crush"; exit 1; }
  mkdir -p "$out/external/lean-crush"
  git -C "$crush" archive "$(git -C "$root" rev-parse HEAD:external/lean-crush)" \
    | tar -x -C "$out/external/lean-crush"
fi
if [ "$group" != C ]; then
  # No dependency: an empty manifest, so that Lake needs no network.
  cat > "$out/lake-manifest.json" <<'EOT'
{"version": "1.3.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "LeanBatfish",
 "lakeDir": ".lake",
 "fixedToolchain": false}
EOT
fi
# The 40-pod models' inputs (policies `guarded` and `plain`) are tracked compressed (hundreds
# of MB otherwise); unpack them, checked against the tracked checksums.
sum=$(command -v sha256sum || echo "shasum -a 256")
for policy in guarded plain; do
  k40=$out/experiments/fattree/spec/$policy/k40/export
  tar -xJf "$k40/inputs.tar.xz" -C "$k40"
  rm "$k40/inputs.tar.xz"
  (cd "$k40" && $sum -c SHA256SUMS) || { echo "the 40-pod export of $policy differs from SHA256SUMS"; exit 1; }
done

if [ "$group" = A ]; then
  rm "$out/LeanBatfish/Theory/Protocol.lean" "$out/LeanBatfish/Theory/SystemProtocol.lean"
  perl -i -ne 'print unless /^import LeanBatfish\.Theory\.(Protocol|SystemProtocol)$/' \
    "$out/LeanBatfish.lean"
  rm "$out/LeanBatfishLib/Lemmas/Theory/Protocol.lean" \
    "$out/LeanBatfishLib/Lemmas/Theory/SystemProtocol.lean"
fi
# The lemmas' documentation names the Methods modules that build on them; drop those remarks.
find "$out/LeanBatfishLib" -name '*.lean' -exec \
  perl -0 -i -pe 's/ ?\(`LeanBatfishLib\.Methods\.[^)]*\)//g' {} +
# A root module importing the group's part of LeanBatfishLib.
(cd "$out" && find LeanBatfishLib -name '*.lean' | sort \
  | sed 's/\.lean$//; s|/|.|g; s/^/import /') > "$out/LeanBatfishLib.lean"
if grep -rq 'Methods' "$out/LeanBatfishLib" "$out/LeanBatfishLib.lean"; then
  echo "the workspace still mentions LeanBatfishLib.Methods"; exit 1
fi
if [ "$group" = A ] && grep -rqE 'Theory\.(Protocol|SystemProtocol)' "$out/LeanBatfish" \
    "$out/LeanBatfish.lean" "$out/LeanBatfishLib" "$out/LeanBatfishLib.lean"; then
  echo "group A's workspace still imports the protocol modules"; exit 1
fi

cat > "$out/lakefile.toml" <<'EOT'
name = "LeanBatfish"
version = "0.1.0"
defaultTargets = ["LeanBatfish", "LeanBatfishLib", "FatTreeSpec", "experiments", "FatTree40"]

# The libraries are compiled to native code, so that `native_decide` and `#eval` run their
# definitions fast. Code in other modules runs in Lean's interpreter.
[[lean_lib]]
name = "LeanBatfish"
precompileModules = true

[[lean_lib]]
name = "LeanBatfishLib"
precompileModules = true

# The vocabulary and the requirements of the properties, compiled like the libraries.
[[lean_lib]]
name = "FatTreeSpec"
roots = []
globs = ["experiments.fattree.spec.Spec", "experiments.fattree.spec.Properties.+"]
precompileModules = true

# The models and the challenges of every policy, and the solutions.
[[lean_lib]]
name = "experiments"
roots = []
globs = ["experiments.fattree.spec.plain.k4.+", "experiments.fattree.spec.plain.k12.+",
  "experiments.fattree.spec.plain.k20.+", "experiments.fattree.spec.plain.Challenges.K4.+",
  "experiments.fattree.spec.plain.Challenges.K12.+", "experiments.fattree.spec.plain.Challenges.K20.+",
  "experiments.fattree.spec.guarded.k4.+", "experiments.fattree.spec.guarded.k12.+",
  "experiments.fattree.spec.guarded.k20.+", "experiments.fattree.spec.guarded.Challenges.K4.+",
  "experiments.fattree.spec.guarded.Challenges.K12.+", "experiments.fattree.spec.guarded.Challenges.K20.+",
  "experiments.fattree.spec.open.k4.+", "experiments.fattree.spec.open.k12.+",
  "experiments.fattree.spec.open.k20.+", "experiments.fattree.spec.open.Challenges.+",
  "experiments.fattree.spec.irregular.k4.+", "experiments.fattree.spec.irregular.k12.+",
  "experiments.fattree.spec.irregular.k20.+", "experiments.fattree.spec.irregular.Challenges.+",
  "experiments.fattree.runs.+"]

# The 40-pod models (policies `guarded` and `plain`) and their challenges, with 4 GB thread
# stacks (Lean v4.36.0 overflows the default ones).
[[lean_lib]]
name = "FatTree40"
roots = []
globs = ["experiments.fattree.spec.guarded.k40.+", "experiments.fattree.spec.guarded.Challenges.K40.+",
  "experiments.fattree.spec.plain.k40.+", "experiments.fattree.spec.plain.Challenges.K40.+"]
moreLeanArgs = ["--tstack=4194304"]
EOT
# The grading scripts and the rules go to an overlay, harness/build/overlay-<group>/, which the
# image copies over the workspace after building it: changing them does not rebuild the
# workspace.
ov=$here/build/overlay-$group
rm -rf "$ov"
mkdir -p "$ov/experiments/fattree/runs"
# The commit the image is built from (in the overlay: the workspace's layer stays cached across
# commits that do not change its content).
git -C "$root" rev-parse HEAD > "$ov/.commit"
cp "$here/files/check.sh" "$here/files/audit.sh" "$ov/"
cp "$here/files/RULES.md" "$ov/experiments/fattree/runs/"
if [ "$group" != A ]; then
  # Groups B and C: the proof must use a CB-graph (`cbgraph=1`).
  perl -i -pe 's/^cbgraph=0$/cbgraph=1/' "$ov/check.sh"
  grep -qx 'cbgraph=1' "$ov/check.sh"
  cp "$here/files/uses-cbgraph.sh" "$ov/"
  cat "$here/files/RULES-b.md" >> "$ov/experiments/fattree/runs/RULES.md"
fi
if [ "$group" = C ]; then
  cat >> "$out/lakefile.toml" <<'EOT'

# The SMT front end (`crush`), for `LeanBatfishLib.Smt`.
[[require]]
name = "crush"
path = "external/lean-crush"
EOT
  # comparator checks the solution's axioms against the challenge's environment, which must
  # therefore declare the trusted solver's axiom: the challenges also import it.
  for f in "$out"/experiments/fattree/spec/*/Challenges/K*/*.lean; do
    perl -0 -i -pe 's/\A/import Crush.Frontend.Tactic\n/' "$f"
    head -1 "$f" | grep -qx 'import Crush.Frontend.Tactic'
  done
  # The trusted solver's axiom is permitted. The audit forbids naming it, so it only comes
  # from `crush`. The proof must be symbolic and use the solver (`symbolic=1`).
  perl -i -pe 's/"permitted_axioms": \["propext", "Quot.sound", "Classical.choice"\]/"permitted_axioms": ["propext", "Quot.sound", "Classical.choice", "Crush.crushSorry"]/' "$ov/check.sh"
  grep -q 'Crush.crushSorry' "$ov/check.sh"
  perl -i -pe 's/^symbolic=0$/symbolic=1/' "$ov/check.sh" "$ov/audit.sh"
  grep -qx 'symbolic=1' "$ov/check.sh" && grep -qx 'symbolic=1' "$ov/audit.sh"
  cp "$here/files/uses-solver.sh" "$here/files/landrun-solvers.sh" "$ov/"
  cat "$here/files/RULES-c.md" >> "$ov/experiments/fattree/runs/RULES.md"
fi
chmod +x "$ov"/*.sh
cp "$here/comparator-native-decide.patch" "$here/build/"
echo "$out" "$ov"
