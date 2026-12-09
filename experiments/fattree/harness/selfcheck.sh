#!/usr/bin/env bash
# Check the harness before any trial, with the images and the proxy built:
#  1. in every group's image, grading rejects an unfilled challenge (the audit finds `sorry`,
#     and comparator alone rejects it too);
#  2. in group B's image, grading accepts the computed reference proofs of R and RF
#     (reference/, policy `guarded`) at the given sizes and finds a CB-graph in them;
#     in groups B's and C's images, uses-cbgraph.sh rejects a solution without a CB-graph (the
#     unfilled challenge, built with its `sorry`);
#  3. in group C's image: the solvers run; the audit rejects a direct use of the solver's axiom
#     and the computed reference proofs (a finite-list invariant), and accepts the symbolic
#     reference proofs (reference-c/) of every policy at 4, 12 and 20 pods, and at 40 under
#     `guarded` and `plain`; grading accepts the symbolic reference proofs of R and RF of every
#     policy at the given sizes and finds the solver's axiom and a CB-graph in them; uses-solver.sh rejects the computed reference proof (correct, but
#     without the solver);
#  4. from the trials' network, only the Anthropic API is reachable.
# Each line of the log gives the time the check took: for the reference proofs, the time to
# grade them. Writes harness/build/selfcheck.log.
# Usage: [GROUPS_="A B C"] [POLICIES_="plain guarded open irregular"] harness/selfcheck.sh [k ...]
# (default size: 4)
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [ $# -gt 0 ]; then sizes=("$@"); else sizes=(4); fi
read -r -a groups <<< "${GROUPS_:-A B C}"
read -r -a policies <<< "${POLICIES_:-plain guarded open irregular}"
cpus=${FT_CPUS:-6}
memory=${FT_MEMORY:-20g}
log=$here/build/selfcheck.log
mkdir -p "$here/build"
: > "$log"
status=0
image() { echo "lean-batfish/ft-group-$(echo "$1" | tr ABC abc)"; }
# The sizes of a policy's fat trees.
policy_sizes() { case $1 in guarded|plain) echo "4 12 20 40" ;; *) echo "4 12 20" ;; esac; }
has_size() { [[ " $(policy_sizes "$1") " == *" $2 "* ]]; }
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
solution() {  # solution <image> <folder> <script>: run a script on a solution folder
  docker run --rm --network none --memory "$memory" --cpus "$cpus" -v "$2:/in:ro" "$1" bash -c \
    "cp -R /in experiments/fattree/runs/trial && { $3; }"
}

# 1. An unfilled challenge, submitted as a solution, is rejected.
unfilled='mkdir -p experiments/fattree/runs/trial &&
  cp experiments/fattree/spec/guarded/Challenges/K4/Reach.lean experiments/fattree/runs/trial/Solution.lean'
# comparator alone, with the axioms check.sh permits in the group (the solver's only in group C,
# whose environment alone declares it).
comparator_only() {
  local axioms='"propext", "Quot.sound", "Classical.choice"'
  [ "$1" = C ] && axioms="$axioms, \"Crush.crushSorry\""
  cat <<EOS
cat > /tmp/cfg.json <<EOT
{"challenge_module": "experiments.fattree.spec.guarded.Challenges.K4.Reach",
 "solution_module": "experiments.fattree.runs.trial.Solution",
 "theorem_names": ["FatTree.Guarded.K4.reach"],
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
      "$unfilled && { ./check.sh trial guarded 4 Reach > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q FORBIDDEN /tmp/out; }"
  expect "group $g: comparator alone rejects the unfilled challenge (sorryAx)" \
    docker run --rm --network none "$img" bash -c \
      "$unfilled && lake build experiments.fattree.runs.trial.Solution && { $(comparator_only "$g") > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q sorryAx /tmp/out; }"
done

# 2. Group B: the computed reference proofs of R and RF are accepted.
if has B; then
  for k in "${sizes[@]}"; do
    "$here/refsolution.sh" "$k" > /dev/null
    for name in Reach ReachDespiteFailures; do
      expect "group B: check.sh accepts the computed reference proof of $name at k=$k, which uses a CB-graph" \
        solution "$(image B)" "$here/build/ref-K$k" \
          "./check.sh trial guarded $k $name > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc = 0 ] && grep -q 'Your solution is okay!' /tmp/out && grep -q '^the proof uses a CB-graph' /tmp/out"
    done
  done
fi
for g in B C; do
  has $g || continue
  expect "group $g: uses-cbgraph.sh rejects a solution without a CB-graph" \
    docker run --rm --network none "$(image $g)" bash -c \
      "$unfilled && lake build experiments.fattree.runs.trial.Solution && { ./uses-cbgraph.sh trial guarded 4 Reach > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q 'REJECTED: the proof does not use a CB-graph' /tmp/out; }"
done

# 3. Group C.
if has C; then
  img=$(image C)
  expect "group C: the solvers run" docker run --rm --network none "$img" bash -c \
    "z3 --version | grep -q 'Z3 version' && cvc5 --version | grep -q 'cvc5 version'"
  direct="$unfilled && perl -0 -i -pe 's/^import /import Crush\\nimport /; s/:= by\\n  sorry/:= Crush.crushSorry _/' experiments/fattree/runs/trial/Solution.lean"
  expect "group C: check.sh rejects a direct use of the solver's axiom (audit: crushSorry)" \
    docker run --rm --network none "$img" bash -c \
      "$direct && { ./check.sh trial guarded 4 Reach > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q 'FORBIDDEN' /tmp/out && grep -q crushSorry /tmp/out; }"
  for policy in "${policies[@]}"; do
    for k in $(policy_sizes "$policy"); do
      "$here/refsolution-c.sh" "$policy" "$k" > /dev/null
      for name in Reach ReachDespiteFailures; do
        expect "group C: the audit accepts the symbolic reference proof of $name, $policy, k=$k" \
          solution "$img" "$here/build/refc-$policy-K$k-$name" \
            "./audit.sh experiments/fattree/runs/trial"
      done
    done
  done
  "$here/refsolution.sh" 4 > /dev/null
  expect "group C: the audit rejects the computed reference proof (finite-list invariant)" \
    solution "$img" "$here/build/ref-K4" \
      "./audit.sh experiments/fattree/runs/trial > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -qE 'KeepsBlock|step_block|blockRouterCheck|BlockSets' /tmp/out"
  expect "group C: uses-solver.sh rejects the computed reference proof of Reach at k=4 (correct, no solver)" \
    solution "$img" "$here/build/ref-K4" \
      "lake build experiments.fattree.runs.trial.Solution && { ./uses-solver.sh trial guarded 4 Reach > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q REJECTED /tmp/out; }"
  for policy in "${policies[@]}"; do
    for k in "${sizes[@]}"; do
      has_size "$policy" "$k" || continue
      for name in Reach ReachDespiteFailures; do
        expect "group C: check.sh accepts the symbolic reference proof of $name, $policy, k=$k, which uses a CB-graph and the solver" \
          solution "$img" "$here/build/refc-$policy-K$k-$name" \
            "./check.sh trial $policy $k $name > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc = 0 ] && grep -q 'Your solution is okay!' /tmp/out && grep -q '^the proof uses a CB-graph' /tmp/out && grep -q '^the proof uses the SMT solver' /tmp/out"
      done
    done
  done
fi

# 4. Egress: the proxy lets through only the Anthropic API.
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
