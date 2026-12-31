#!/usr/bin/env bash
# Assemble the agents' workspace from the committed repository (HEAD): the shared part in
# harness/build/ws/ (LeanBatfish, the definitions; the rules and the grading scripts), and the
# network of each cell in harness/build/spec-<cell>/.
#   Left out: LeanBatfishLib (it has the proof of the general theorem, in Methods/SecurityLevels, and
#   nothing else about IPsec), the repository's networks, documents and tools, the reference proofs
#   and the plan. No workspace says that there are other cells.
# Usage: harness/workspace.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
exp=experiments/levels
out=$here/build
rm -rf "$out"/ws "$out"/spec-*
mkdir -p "$out/ws/solution"
git -C "$root" archive HEAD lean-toolchain LeanBatfish.lean LeanBatfish | tar -x -C "$out/ws"
git -C "$root" rev-parse HEAD:LeanBatfish > "$out/ws/.commit"  # the library's, so that its layer is reused
cat > "$out/ws/lake-manifest.json" <<'EOT'
{"version": "1.3.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "LeanBatfish",
 "lakeDir": ".lake",
 "fixedToolchain": false}
EOT
cat > "$out/ws/lakefile.toml" <<'EOT'
name = "LeanBatfish"
version = "0.1.0"
defaultTargets = ["LeanBatfish", "spec"]

# Compiled to native code, so that `native_decide` runs its definitions fast. Code in other modules
# runs in Lean's interpreter.
[[lean_lib]]
name = "LeanBatfish"
precompileModules = true

[[lean_lib]]
name = "spec"
roots = []
globs = ["spec.+"]

[[lean_lib]]
name = "solution"
roots = []
globs = ["solution.+"]
EOT
cp "$here"/files/{check.sh,audit.sh,RULES.md} "$out/ws/"
cp "$here/comparator-native-decide.patch" "$out/"
for cell in $(cd "$here" && python3 -B -c 'from cells import CELLS; print(*CELLS)'); do
  spec=$out/spec-$cell
  mkdir -p "$spec"
  folder=$(cd "$here" && python3 -B -c 'import sys; from cells import folder; print(folder(sys.argv[1]))' "$cell")
  git -C "$root" archive "HEAD:$exp/spec/$folder" | tar -x -C "$spec"
  # A table too large for the repository is drawn again; its checksum is in the repository.
  if [ -f "$spec/links.sha256" ]; then
    [ -f "$spec/links.txt" ] || { python3 -B "$here/../generate_random.py" "${folder%r}"; cp "$here/../spec/$folder/links.txt" "$spec/"; }
    (cd "$spec" && shasum -a 256 -c links.sha256)
    mv "$spec/links.sha256" "$out/$folder.sha256"
  fi
  [ ! -f "$spec/export/viModel.json.xz" ] || xz -d "$spec/export/viModel.json.xz"
  (cd "$here" && CELL=$cell SPEC=$spec python3 -B -c '
import os; from pathlib import Path; from cells import challenge, readme
c, d = os.environ["CELL"], Path(os.environ["SPEC"])
(d / "Challenge.lean").write_text(challenge(c)); (d / "README.md").write_text(readme(c))')
done
# Nothing in a workspace may point to the proof, the document or the other cells.
if grep -rnE 'LeanBatfishLib|ipsec-levels|security-levels|experiments/|native_decide' \
    "$out"/ws/LeanBatfish "$out"/ws/LeanBatfish.lean "$out"/spec-* | grep -v 'Model.lean.*do not matter' | head; then :; fi
if grep -rqE 'LeanBatfishLib|ipsec-levels|security-levels|experiments/|Plan\b|tunnels_all' \
    "$out"/ws "$out"/spec-*; then echo "the workspace leaks"; exit 1; fi
if grep -rlE '^!.' "$out"/spec-*/configs | head -1 | grep -q .; then echo "comments in the configurations"; exit 1; fi
echo "$out"
