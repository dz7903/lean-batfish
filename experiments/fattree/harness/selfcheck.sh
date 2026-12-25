#!/usr/bin/env bash
# Check the harness before any trial, with the images built:
#  1. in every group's image, grading rejects an unfilled challenge (the audit finds `sorry`, and
#     comparator alone rejects it too);
#  2. in groups B's and C's images, uses-cbgraph.sh rejects a solution without a CB-graph, and in
#     group C's the solvers run, uses-solver.sh rejects a solution without the solver, and the
#     audit rejects a direct use of the solver's axiom;
#  3. from the trials' network, only the Anthropic API is reachable.
# There is no reference proof: that grading accepts a correct proof is seen in the 4-pod trials,
# which run first. Writes harness/build/selfcheck.log.
# Usage: harness/selfcheck.sh
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
read -r -a groups <<< "${GROUPS_:-A B C}"
cpus=${FT_CPUS:-6}
memory=${FT_MEMORY:-20g}
log=$here/build/selfcheck.log
mkdir -p "$here/build"
: > "$log"
status=0
image() { echo "lean-batfish/ftl-group-$(echo "$1" | tr ABC abc)"; }
has() { [[ " ${groups[*]} " == *" $1 "* ]]; }
say() { echo "$*" | tee -a "$log"; }
# Every check succeeds only on positive evidence (a message in the output), so that a check
# meant to see a rejection does not pass when the container itself fails to start.
expect() {  # expect <label> <command...>: the command must succeed
  local label=$1; shift
  local t0=$SECONDS
  "$@" >> "$log" 2>&1
  local rc=$?
  if [ $rc = 0 ]; then
    say "ok   $label ($((SECONDS - t0)) s)"
  else
    say "FAIL $label (exit $rc, $((SECONDS - t0)) s)"; status=1
  fi
}
# 1. An unfilled challenge, submitted as a solution, is rejected.
unfilled='mkdir -p experiments/fattree/runs/trial &&
  cp experiments/fattree/spec/tenants/Challenges/K4/AllDestinations.lean experiments/fattree/runs/trial/Solution.lean'
# comparator alone, with the axioms check.sh permits in the group (the solver's only in group C,
# whose environment alone declares it).
comparator_only() {
  local axioms='"propext", "Quot.sound", "Classical.choice"'
  [ "$1" = C ] && axioms="$axioms, \"Crush.crushSorry\""
  cat <<EOS
cat > /tmp/cfg.json <<EOT
{"challenge_module": "experiments.fattree.spec.tenants.Challenges.K4.AllDestinations",
 "solution_module": "experiments.fattree.runs.trial.Solution",
 "theorem_names": ["FatTree.Tenants.K4.all_destinations"],
 "permitted_axioms": [$axioms],
 "permit_native_decide": true}
EOT
lake env comparator /tmp/cfg.json
EOS
}
for g in "${groups[@]}"; do
  img=$(image "$g")
  expect "group $g: check.sh rejects the unfilled challenge (audit: sorry)" \
    docker run --rm --network none "$img" bash -c \
      "$unfilled && { ./check.sh trial tenants 4 AllDestinations > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q FORBIDDEN /tmp/out; }"
  expect "group $g: comparator alone rejects the unfilled challenge (sorryAx)" \
    docker run --rm --network none "$img" bash -c \
      "$unfilled && lake build experiments.fattree.runs.trial.Solution && { $(comparator_only "$g") > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q sorryAx /tmp/out; }"
done

# 2. The methods the rules require.
for g in B C; do
  has $g || continue
  expect "group $g: uses-cbgraph.sh rejects a solution without a CB-graph" \
    docker run --rm --network none "$(image $g)" bash -c \
      "$unfilled && lake build experiments.fattree.runs.trial.Solution && { ./uses-cbgraph.sh trial tenants 4 AllDestinations > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q 'REJECTED: the proof does not use a CB-graph' /tmp/out; }"
done

if has C; then
  img=$(image C)
  expect "group C: the solvers run" docker run --rm --network none "$img" bash -c \
    "z3 --version | grep -q 'Z3 version' && cvc5 --version | grep -q 'cvc5 version'"
  direct="$unfilled && perl -0 -i -pe 's/^import /import Crush\\nimport /; s/:= by\\n  sorry/:= Crush.crushSorry _/' experiments/fattree/runs/trial/Solution.lean"
  expect "group C: check.sh rejects a direct use of the solver's axiom (audit: crushSorry)" \
    docker run --rm --network none "$img" bash -c \
      "$direct && { ./check.sh trial tenants 4 AllDestinations > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q 'FORBIDDEN' /tmp/out && grep -q crushSorry /tmp/out; }"
  expect "group C: uses-solver.sh rejects a solution without the solver" \
    docker run --rm --network none "$img" bash -c \
      "$unfilled && lake build experiments.fattree.runs.trial.Solution && { ./uses-solver.sh trial tenants 4 AllDestinations > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q REJECTED /tmp/out; }"
fi

# 3. Egress: the proxy lets through only the Anthropic API.
img=$(image "${groups[0]}")
docker network inspect ft-internal > /dev/null 2>&1 || docker network create --internal ft-internal > /dev/null
if [ -z "$(docker ps -q -f name=^ft-proxy$)" ]; then
  docker rm -f ft-proxy > /dev/null 2>&1
  docker run -d --name ft-proxy --network bridge lean-batfish/ft-proxy > /dev/null
  docker network connect ft-internal ft-proxy
fi
proxy='-e HTTPS_PROXY=http://ft-proxy:8888 -e HTTP_PROXY=http://ft-proxy:8888'
expect "egress: api.anthropic.com is reachable through the proxy" \
  docker run --rm --network ft-internal $proxy "$img" \
    curl -sS -m 20 -o /dev/null https://api.anthropic.com
expect "egress: github.com is refused by the proxy" \
  docker run --rm --network ft-internal $proxy "$img" bash -c \
    'curl -sS -m 20 -o /dev/null https://github.com 2> /tmp/err; rc=$?; cat /tmp/err; [ $rc != 0 ] && grep -qiE "403|tunnel" /tmp/err'
expect "egress: no route out without the proxy" \
  docker run --rm --network ft-internal "$img" bash -c \
    'curl -sS -m 20 -o /dev/null https://api.anthropic.com 2> /tmp/err; rc=$?; cat /tmp/err; [ $rc != 0 ] && grep -qiE "resolve|connect|timed out" /tmp/err'

say "selfcheck: $([ $status = 0 ] && echo passed || echo FAILED), log in $log"
exit $status
