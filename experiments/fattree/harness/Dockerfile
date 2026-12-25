# The workspace image of a group: Lean v4.36.0, Claude Code, comparator, lean4export and
# landrun on Debian trixie, and the group's workspace at /work with its modules prebuilt (the
# models of the four fat trees included). Group C's image also has the SMT solvers Z3 and cvc5
# (Z3's arm64 build needs glibc 2.38, hence trixie).
# Build context: harness/build (holding ws-<group>/ and the comparator patch, from
# harness/workspace.sh), and overlay-<group>/ (its grading scripts and rules). The 40-pod model overflows the stack on Lean v4.36.0 unless the stack
# limit is large and finite (with `unlimited`, Lean's main thread keeps a small stack), so:
#   docker build --ulimit stack=4294967296:4294967296 -f harness/Dockerfile \
#     --build-arg GROUP=A --build-arg TOOLS=a -t lean-batfish/ftxl-group-a harness/build
# (TOOLS is the group's letter in lower case, as stage names must be.)
# harness/build-images.sh does all of it.
ARG GROUP
ARG TOOLS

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

FROM debian:trixie-slim AS solvers
ARG TARGETARCH
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl unzip \
 && rm -rf /var/lib/apt/lists/*
WORKDIR /s
RUN case "$TARGETARCH" in \
      arm64) z3=z3-5.3.1-arm64-glibc-2.38; cvc=cvc5-Linux-arm64-static ;; \
      amd64) z3=z3-5.3.1-x64-glibc-2.39; cvc=cvc5-Linux-x86_64-static ;; \
      *) echo "unsupported architecture $TARGETARCH"; exit 1 ;; esac \
 && curl -sSfLO https://github.com/Z3Prover/z3/releases/download/z3-5.3.1/$z3.zip \
 && curl -sSfLO https://github.com/cvc5/cvc5/releases/download/cvc5-1.3.2/$cvc.zip \
 && unzip -q $z3.zip && unzip -q $cvc.zip \
 && mkdir /out && cp $z3/bin/z3 $cvc/bin/cvc5 /out/

FROM golang:1.24-bookworm AS landrun
ENV GOTOOLCHAIN=auto
RUN git clone --depth 1 https://github.com/Zouuup/landrun /src \
 && cd /src && go build -o /landrun ./cmd/landrun

FROM base AS common
COPY --from=tools /home/agent/src/lean4export/.lake/build/bin/lean4export /opt/tools/
COPY --from=tools /home/agent/src/comparator/.lake/build/bin/comparator /opt/tools/
COPY --from=landrun /landrun /opt/tools/

# What a group's image has besides the workspace: the solvers, for group C only.
FROM common AS tools-a
FROM common AS tools-b
FROM common AS tools-c
COPY --from=solvers /out/z3 /out/cvc5 /opt/tools/
RUN z3 --version && cvc5 --version | head -1

FROM tools-${TOOLS} AS prebuilt
ARG GROUP
COPY --chown=agent:agent ws-${GROUP}/ /work/
WORKDIR /work
# Four threads: these images were built while other trials ran on the machine.
RUN LEAN_NUM_THREADS=4 lake build LeanBatfish LeanBatfishLib FatTreeSpec experiments

# The 40-pod models: about 30 minutes, and the large stack limit of the build command above.
FROM prebuilt AS built
RUN ulimit -s 4194304 && LEAN_NUM_THREADS=4 lake build

# The grading scripts and the rules (harness/build/overlay-<group>/), last, so that changing
# them does not rebuild the workspace.
FROM built AS group
ARG GROUP
COPY --chown=agent:agent overlay-${GROUP}/ /work/
