# The images of the scaling experiment: Lean v4.36.0, Claude Code, comparator, lean4export and landrun
# on Debian trixie, and a cell's workspace at /work, prebuilt. The stage `library` is shared by the
# cells; an image differs from another only in the last layers, the cell's own `spec/`.
# Build context: harness/build (from harness/workspace.sh). harness/build-images.sh does all of it.
ARG CELL

FROM node:22-trixie-slim AS base
RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git perl procps less unzip \
 && rm -rf /var/lib/apt/lists/*
RUN npm install -g @anthropic-ai/claude-code@2.1.311 && npm cache clean --force
RUN useradd -m -s /bin/bash agent && mkdir -p /opt/elan /opt/tools /work \
 && chown agent:agent /opt/elan /work
ENV ELAN_HOME=/opt/elan PATH=/opt/tools:/opt/elan/bin:$PATH
USER agent
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --no-modify-path --default-toolchain leanprover/lean4:v4.36.0 \
 && elan toolchain install leanprover/lean4:v4.36.0 && lean --version

FROM base AS tools
WORKDIR /home/agent/src
# No v4.36.0 tags exist for these two; their nearest tags build unchanged on v4.36.0.
RUN git clone --depth 1 --branch v4.36.0-rc1 https://github.com/leanprover/lean4export \
 && cd lean4export && echo leanprover/lean4:v4.36.0 > lean-toolchain && lake build
# comparator, patched to accept the auxiliary axioms of `native_decide` (`decide p = true`),
# which replace `Lean.ofReduceBool` since Lean v4.27; see comparator-native-decide.patch.
COPY comparator-native-decide.patch /home/agent/src/
RUN git clone --depth 1 --branch v4.35.0 https://github.com/leanprover/comparator \
 && cd comparator && git apply ../comparator-native-decide.patch \
 && echo leanprover/lean4:v4.36.0 > lean-toolchain && lake build

FROM golang:1.24-bookworm AS landrun
ENV GOTOOLCHAIN=auto
RUN git clone --depth 1 https://github.com/Zouuup/landrun /src \
 && cd /src && go build -o /landrun ./cmd/landrun

FROM base AS common
COPY --from=tools /home/agent/src/lean4export/.lake/build/bin/lean4export /opt/tools/
COPY --from=tools /home/agent/src/comparator/.lake/build/bin/comparator /opt/tools/
COPY --from=landrun /landrun /opt/tools/

FROM common AS library
COPY --chown=agent:agent ws/ /work/
WORKDIR /work
RUN LEAN_NUM_THREADS=8 lake build LeanBatfish

FROM library AS cell
ARG CELL
COPY --chown=agent:agent spec-${CELL}/ /work/spec/
RUN lake build spec
