#!/usr/bin/env bash
# Check the harness before any trial, with the images and the proxy built:
#  1. in every group's image, grading rejects an unfilled challenge (the audit finds `sorry`,
#     and comparator alone rejects it too), and `value.sh` rejects a `tolerance` that Lean
#     does not compute;
#  2. in group C's image: the solvers run; the audit rejects a direct use of the solver's
#     axiom; grading accepts the reference proofs (reference/) of both assignments at the given
#     sizes, finds the solver's axiom in them, and reads the tolerance the generator computed
#     (answers.json);
#  3. from the trials' network, only the Anthropic API is reachable.
# The reference proof is symbolic and needs the SMT library, so only group C's image can grade
# it; the three images share the grading scripts but for the solver's axiom and the rules on
# the method. Each line of the log gives the time the check took: for the reference proofs, the
# time to grade them. Writes harness/build/selfcheck.log.
# Usage: [GROUPS_="A B C"] [ASSIGNMENTS_="light heavy"] harness/selfcheck.sh [k ...]
# (default size: 4)
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [ $# -gt 0 ]; then sizes=("$@"); else sizes=(4); fi
read -r -a groups <<< "${GROUPS_:-A B C}"
read -r -a assignments <<< "${ASSIGNMENTS_:-light heavy}"
cpus=${FT_CPUS:-6}
memory=${FT_MEMORY:-20g}
log=$here/build/selfcheck.log
mkdir -p "$here/build"
: > "$log"
status=0
image() { echo "lean-batfish/tol-group-$(echo "$1" | tr ABC abc)"; }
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
    "cp -R /in experiments/tolerance/runs/trial && { $3; }"
}

# 1. An unfilled challenge, submitted as a solution, is rejected; so is a tolerance that is
#    not computed.
unfilled='mkdir -p experiments/tolerance/runs/trial &&
  cp experiments/tolerance/spec/light/Challenges/K4/FaultTolerance.lean experiments/tolerance/runs/trial/Solution.lean'
comparator_only='cat > /tmp/cfg.json <<EOT
{"challenge_module": "experiments.tolerance.spec.light.Challenges.K4.FaultTolerance",
 "solution_module": "experiments.tolerance.runs.trial.Solution",
 "theorem_names": ["Tolerance.Light.K4.tolerates", "Tolerance.Light.K4.not_more"],
 "definition_names": ["Tolerance.Light.K4.tolerance"],
 "permitted_axioms": ["propext", "Quot.sound", "Classical.choice", "Crush.crushSorry"],
 "permit_native_decide": true}
EOT
lake env comparator /tmp/cfg.json'
chosen="$unfilled && perl -0 -i -pe 's/def tolerance : Nat := sorry/noncomputable def tolerance : Nat := Classical.choice ⟨0⟩/' experiments/tolerance/runs/trial/Solution.lean"
for g in "${groups[@]}"; do
  img=$(image "$g")
  expect "group $g: check.sh rejects the unfilled challenge (audit: sorry)" \
    docker run --rm --network none "$img" bash -c \
      "$unfilled && { ./check.sh trial light 4 > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q FORBIDDEN /tmp/out; }"
  expect "group $g: comparator alone rejects the unfilled challenge (sorryAx)" \
    docker run --rm --network none "$img" bash -c \
      "$unfilled && lake build experiments.tolerance.runs.trial.Solution && { $comparator_only > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q sorryAx /tmp/out; }"
  expect "group $g: value.sh rejects a tolerance defined by choice" \
    docker run --rm --network none "$img" bash -c \
      "$chosen && lake build experiments.tolerance.runs.trial.Solution && { ./value.sh trial light 4 > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q REJECTED /tmp/out; }"
done

# 2. Group C: the reference proofs are accepted.
if has C; then
  img=$(image C)
  expect "group C: the solvers run" docker run --rm --network none "$img" bash -c \
    "z3 --version | grep -q 'Z3 version' && cvc5 --version | grep -q 'cvc5 version'"
  direct="$unfilled && perl -0 -i -pe 's/^import /import Crush\\nimport /; s/:= by\\n  sorry/:= Crush.crushSorry _/g' experiments/tolerance/runs/trial/Solution.lean"
  expect "group C: check.sh rejects a direct use of the solver's axiom (audit: crushSorry)" \
    docker run --rm --network none "$img" bash -c \
      "$direct && { ./check.sh trial light 4 > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc != 0 ] && grep -q 'FORBIDDEN' /tmp/out && grep -q crushSorry /tmp/out; }"
  for assignment in "${assignments[@]}"; do
    for k in "${sizes[@]}"; do
      "$here/refsolution.sh" "$assignment" "$k" > /dev/null
      want=$(python3 -c "import json; print(json.load(open('$here/../answers.json'))['$assignment/k$k']['tolerance'])")
      expect "group C: check.sh accepts the reference proof, $assignment, k=$k: it uses the solver, and the tolerance is $want" \
        solution "$img" "$here/build/ref-$assignment-K$k" \
          "./check.sh trial $assignment $k > /tmp/out 2>&1; rc=\$?; cat /tmp/out; [ \$rc = 0 ] && grep -q 'Your solution is okay!' /tmp/out && grep -q '^the proof uses the SMT solver' /tmp/out && grep -qx 'tolerance = $want' /tmp/out"
    done
  done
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
