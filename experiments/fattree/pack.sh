#!/usr/bin/env bash
# Pack the inputs of the 20-pod model (hundreds of MB) for git: export/inputs.tar.xz and
# export/SHA256SUMS.
set -euo pipefail
cd "$(dirname "$0")/spec/policies"
for k in 12; do
  (cd k$k/export && sha256sum viModel.json layer3Edges.json bgpEdges.json > SHA256SUMS \
    && tar -c viModel.json layer3Edges.json bgpEdges.json | xz -T8 > inputs.tar.xz && du -h inputs.tar.xz)
done
