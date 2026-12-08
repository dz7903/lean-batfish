#!/usr/bin/env bash
# Start trials detached from the terminal (they take hours), so that they survive the shell
# that started them; on macOS under caffeinate, so that the machine stays awake. The arguments
# are run_all.py's. Needs CLAUDE_CODE_OAUTH_TOKEN or ANTHROPIC_API_KEY in the environment, and
# the images, checked by harness/selfcheck.sh.
# Progress: results/main.log; summary: harness/summarize.py.
# Usage: harness/launch.sh [--groups A,B,C] [--policies plain,open] [--properties R,RF] [--sizes 4,12] ...
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 -B "$here/run_all.py" "$@" --dry-run > /dev/null   # the arguments are well formed
[ -n "${CLAUDE_CODE_OAUTH_TOKEN:-}${ANTHROPIC_API_KEY:-}" ] \
  || { echo "set CLAUDE_CODE_OAUTH_TOKEN or ANTHROPIC_API_KEY"; exit 2; }
grep -q '^selfcheck: passed' "$here/build/selfcheck.log" 2> /dev/null \
  || { echo "the self-check has not passed (harness/selfcheck.sh)"; exit 2; }
mkdir -p "$here/../results"
log=$here/../results/main.log
awake=()
command -v caffeinate > /dev/null && awake=(caffeinate -dims)
nohup "${awake[@]}" python3 -B "$here/run_all.py" "$@" >> "$log" 2>&1 < /dev/null &
disown
echo "started; progress in $log"
