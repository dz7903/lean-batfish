#!/usr/bin/env bash
# Build the groups' images (lean-batfish/ftxl-group-a, -b, -c) and the proxy's from the committed
# repository: assemble every workspace and overlay first (workspace.sh), then build the images
# (Dockerfile), in parallel, since they share the build context harness/build/. Logs in
# harness/build/image-<group>.log. A group's image takes one to two hours the first time (the
# libraries, then the models; each 40-pod one needs 14 GB of memory). Changing only the grading
# scripts or the rules (the overlay) rebuilds only the image's last layer.
# Usage: harness/build-images.sh [A] [B] [C]      (default: all three)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [ $# -gt 0 ]; then groups=("$@"); else groups=(A B C); fi
mkdir -p "$here/build"
docker build -t lean-batfish/ft-proxy "$here/proxy"
for g in "${groups[@]}"; do
  "$here/workspace.sh" "$g"
done
pids=()
for g in "${groups[@]}"; do
  lower=$(echo "$g" | tr ABC abc)
  tag=lean-batfish/ftxl-group-$lower
  docker build --ulimit stack=4294967296:4294967296 --progress=plain -f "$here/Dockerfile" \
    --build-arg GROUP="$g" --build-arg TOOLS="$lower" -t "$tag" "$here/build" \
    > "$here/build/image-$g.log" 2>&1 &
  pids+=($!)
done
status=0
for i in "${!groups[@]}"; do
  g=${groups[$i]}
  tag=lean-batfish/ftxl-group-$(echo "$g" | tr ABC abc)
  if wait "${pids[$i]}"; then
    echo "built $tag"
  else
    tail -30 "$here/build/image-$g.log"; echo "building $tag failed"; status=1
  fi
done
exit $status
