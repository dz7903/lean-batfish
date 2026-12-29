#!/usr/bin/env bash
# Start trials detached from the terminal (they take hours), so that they survive the shell
# that started them: on Linux with systemd, as a user service (`ftg-trials`), outside the
# starting session's cgroup, which `nohup` does not leave (stopping that session's scope would
# kill the trials); otherwise under nohup, on macOS also under caffeinate, so that the machine
# stays awake. The arguments
# are run_all.py's. Needs CLAUDE_CODE_OAUTH_TOKEN or ANTHROPIC_API_KEY in the environment, and
# the images, checked by harness/selfcheck.sh.
# Progress: results/main.log; summary: harness/summarize.py.
# Usage: harness/launch.sh [--groups A,B,C] [--properties X,XF] [--sizes 4,20] ...
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 -B "$here/run_all.py" "$@" --dry-run > /dev/null   # the arguments are well formed
[ -n "${CLAUDE_CODE_OAUTH_TOKEN:-}${ANTHROPIC_API_KEY:-}" ] \
  || { echo "set CLAUDE_CODE_OAUTH_TOKEN or ANTHROPIC_API_KEY"; exit 2; }
grep -q '^selfcheck: passed' "$here/build/selfcheck.log" 2> /dev/null \
  || { echo "the self-check has not passed (harness/selfcheck.sh)"; exit 2; }
mkdir -p "$here/../results"
log=$(cd "$here/.." && pwd)/results/main.log
if command -v systemd-run > /dev/null && systemctl --user show-environment > /dev/null 2>&1; then
  if systemctl --user is-active --quiet ftg-trials; then
    echo "ftg-trials is already running (systemctl --user stop ftg-trials)"; exit 2
  fi
  # The credential goes through a file only this user can read, removed once the service has
  # started (systemd reads it at the start).
  envfile=$(umask 077 && mktemp "${XDG_RUNTIME_DIR:-/tmp}/fattree-env.XXXXXX")
  trap 'rm -f "$envfile"' EXIT
  for v in CLAUDE_CODE_OAUTH_TOKEN ANTHROPIC_API_KEY; do
    if [ -n "${!v:-}" ]; then printf '%s=%s\n' "$v" "${!v}" >> "$envfile"; fi
  done
  systemd-run --user --unit=ftg-trials --collect --quiet --same-dir \
    --setenv=PATH="$PATH" --setenv=FT_CPUS="${FT_CPUS:-6}" --setenv=FT_MEMORY="${FT_MEMORY:-20g}" --setenv=FT_STOP_WEEKLY="${FT_STOP_WEEKLY:-0}" --setenv=FT_PERSIST="${FT_PERSIST:-0}" --property=EnvironmentFile="$envfile" \
    --property=StandardOutput=append:"$log" --property=StandardError=append:"$log" \
    "$(command -v python3)" -B "$here/run_all.py" "$@"
  echo "started as the user service ftg-trials; progress in $log"
else
  awake=()
  command -v caffeinate > /dev/null && awake=(caffeinate -dims)
  nohup "${awake[@]}" python3 -B "$here/run_all.py" "$@" >> "$log" 2>&1 < /dev/null &
  disown
  echo "started; progress in $log"
fi
