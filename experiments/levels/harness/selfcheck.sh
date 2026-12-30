#!/usr/bin/env bash
# Checks before any trial, with the images built:
#  1. in every cell's image, grading rejects the unfilled challenge (the audit and comparator, each alone);
#  2. in every cell's image, grading accepts our reference proof (../reference), so that every challenge
#     can be proved within the containers' limits;
#  3. from the trials' network, only the Anthropic API is reachable.
# A check passes only on positive evidence. Usage: harness/selfcheck.sh [cell ...], in lower case. Writes harness/build/selfcheck.log.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
log=$here/build/selfcheck.log; : > "$log"; status=0
limits=(--memory "${LEVELS_MEMORY:-7g}" --cpus "${LEVELS_CPUS:-3}")
say() { echo "$*" | tee -a "$log"; }
expect() {
  local label=$1 t0=$SECONDS; shift
  if "$@" >> "$log" 2>&1; then say "ok   $label ($((SECONDS - t0)) s)"; else say "FAIL $label"; status=1; fi
}
ref=$(mktemp -d)
python3 -B - "$here" "$root" "$ref" <<'EOP'
import shutil, sys
from pathlib import Path
here, root, ref = map(Path, sys.argv[1:])
sys.path.insert(0, str(here))
from cells import CELLS, FAMILY, FIXED, FUNCTIONS, statement
for c in CELLS:
    d = ref / c.lower(); d.mkdir()
    if c in FUNCTIONS:
        shutil.copy(here.parent / "reference/Family.lean", d)
        shutil.copy(root / "LeanBatfishLib/Methods/SecurityLevels.lean", d / "Plan.lean")
        args = {"2xL": "2 levels (by omega)", "Sx1": "sites 1 h", "SxL": "sites levels h",
                **{f: f"{n} {n} (by decide)" for f, n in FIXED.items()}}[c]
        (d / "Solution.lean").write_text("import solution.Family\n\nnamespace Company\nopen LeanBatfish.Ipsec\n\n"
            + statement(c) + f" :=\n  Reference.same_level_tunnels {args}\n\nend Company\n")
    else:
        # The direct proof takes a quarter of an hour at 8x8.
        name = "Negation" if c == "1x1" else "Once" if c in ("8x8", "16x16") else "Direct"
        shutil.copy(here.parent / f"reference/{name}.lean", d / "Solution.lean")
EOP
for cell in ${*:-$(ls "$ref")}; do
  img=lean-batfish/levels:$cell
  expect "$cell: the audit rejects the unfilled challenge" docker run --rm --network none "${limits[@]}" "$img" bash -c \
    'cp spec/Challenge.lean solution/Solution.lean; ./check.sh > /tmp/o 2>&1; r=$?; cat /tmp/o; [ $r != 0 ] && grep -q FORBIDDEN /tmp/o'
  expect "$cell: comparator alone rejects it" docker run --rm --network none "${limits[@]}" "$img" bash -c \
    'cp spec/Challenge.lean solution/Solution.lean; sed -i "s#^./audit.sh.*##" check.sh; ./check.sh > /tmp/o 2>&1; r=$?; cat /tmp/o; [ $r != 0 ] && grep -q sorryAx /tmp/o'
  expect "$cell: the reference proof is accepted" docker run --rm --network none "${limits[@]}" -v "$ref/$cell:/in:ro" "$img" bash -c \
    'rm -rf solution; cp -R /in solution; ./check.sh > /tmp/o 2>&1; r=$?; cat /tmp/o; [ $r = 0 ] && grep -q "Your solution is okay!" /tmp/o'
done
(cd "$here" && python3 -B -c 'from run_trial import ensure_network; ensure_network()')
curl_in="docker run --rm --network levels-internal -e HTTPS_PROXY=http://levels-proxy:8888 lean-batfish/levels:1x1 curl -sS -m 20 -o /dev/null -w %{http_code}"
expect "egress: the API is reachable" bash -c "$curl_in https://api.anthropic.com/v1/models | grep -q 401"
expect "egress: github.com is blocked" bash -c "! $curl_in https://github.com 2>/dev/null | grep -q '^[23]'"
expect "egress: no direct route" bash -c "! docker run --rm --network levels-internal lean-batfish/levels:1x1 curl -sS -m 10 -o /dev/null https://1.1.1.1 2>/dev/null"
[ $status = 0 ] && say "selfcheck: passed" || say "selfcheck: FAILED"
exit $status
