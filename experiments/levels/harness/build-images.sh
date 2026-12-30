#!/usr/bin/env bash
# Build the cells' images, lean-batfish/levels:<cell>, and the proxy's, from the committed repository.
# The first takes about 20 minutes (the tools and the library), the others a few minutes at most.
# Usage: harness/build-images.sh [CELL ...]      (default: all)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
"$here/workspace.sh"
docker build -q -t lean-batfish/levels-proxy "$here/proxy"
cells=("$@")
[ $# -gt 0 ] || read -r -a cells <<< "$(cd "$here" && python3 -B -c 'from cells import CELLS; print(*CELLS)')"
for cell in "${cells[@]}"; do
  tag=$(echo "$cell" | tr A-Z a-z)
  docker build --ulimit stack=4294967296:4294967296 --progress=plain -f "$here/Dockerfile" \
    --build-arg CELL="$cell" -t "lean-batfish/levels:$tag" "$here/build" > "$here/build/image-$cell.log" 2>&1 \
    || { tail -30 "$here/build/image-$cell.log"; echo "building $cell failed"; exit 1; }
  echo "built lean-batfish/levels:$tag"
done
