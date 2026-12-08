#!/usr/bin/env bash
# Build the groups' images (lean-batfish/ft-group-a, -b, -c) and the proxy's from the committed
# repository: assemble each workspace (workspace.sh), then build it into an image (Dockerfile).
# Logs in harness/build/image-<group>.log. A group's image takes about 40 minutes the first
# time (the libraries, then the four models; the 40-pod one needs 14 GB of memory).
# Usage: harness/build-images.sh [A] [B] [C]      (default: all three)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [ $# -gt 0 ]; then groups=("$@"); else groups=(A B C); fi
mkdir -p "$here/build"
docker build -t lean-batfish/ft-proxy "$here/proxy"
for g in "${groups[@]}"; do
  "$here/workspace.sh" "$g"
  lower=$(echo "$g" | tr ABC abc)
  tag=lean-batfish/ft-group-$lower
  docker build --ulimit stack=4294967296:4294967296 --progress=plain -f "$here/Dockerfile" \
    --build-arg GROUP="$g" --build-arg TOOLS="$lower" -t "$tag" "$here/build" \
    > "$here/build/image-$g.log" 2>&1 \
    || { tail -30 "$here/build/image-$g.log"; echo "building $tag failed"; exit 1; }
  echo "built $tag"
done
