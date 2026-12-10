#!/usr/bin/env bash
# Export the experiment's networks with Batfish (`tools/export.py`, with the Batfish service
# running: `tools/batfish/run.sh`) and pack the inputs of the 20-pod models, which are too
# large to track as they are (70 MB each): `export/inputs.tar.xz` (under 1 MB) and
# `export/SHA256SUMS`. With `--pack`, only pack what is already exported.
# Usage: experiments/tolerance/export.sh [--pack]        (from the repository's root)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
python=$root/.venv/bin/python
[ -x "$python" ] || python=python3
if [ "${1:-}" != --pack ]; then
  "$python" "$root/tools/export.py" --force "$here"/spec/*/k*
fi
sum=$(command -v sha256sum || echo "shasum -a 256")
for dir in "$here"/spec/*/k20/export; do
  (cd "$dir" && $sum viModel.json layer3Edges.json bgpEdges.json > SHA256SUMS \
    && tar -cJf inputs.tar.xz viModel.json layer3Edges.json bgpEdges.json)
  echo "packed $dir/inputs.tar.xz ($(du -h "$dir/inputs.tar.xz" | cut -f1))"
done
