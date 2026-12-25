#!/usr/bin/env bash
# Pack the inputs of the 20- and 40-pod models (hundreds of MB) for git: export/inputs.tar.xz and
# export/SHA256SUMS.
set -euo pipefail
cd "$(dirname "$0")/spec/tenants"
for k in 20 40; do
  (cd k$k/export && sha256sum viModel.json layer3Edges.json bgpEdges.json > SHA256SUMS \
    && tar -c viModel.json layer3Edges.json bgpEdges.json | xz -T8 > inputs.tar.xz && du -h inputs.tar.xz)
done
