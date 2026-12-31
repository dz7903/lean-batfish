#!/usr/bin/env python3
"""Run one trial of the scaling experiment, then grade it (adapted from the fat-tree experiment).

    run_trial.py <cell> <repetition> [--hours T] [--tokens K]

The agent (Claude Code, headless) runs in a fresh container of its cell's image, on a Docker network
without a route out; the allowlist proxy is its only way to the internet. The trial ends when the
agent stops, at T hours, or at K tokens. Then its `solution/` is copied out to `runs/<id>/` and graded
in another fresh container of the same image, without network.

Writes `results/<id>/`: `prompt.txt`, `transcript.jsonl` (the agent's stream), `stderr.log`,
`check.log` and `meta.json`.

Needs `CLAUDE_CODE_OAUTH_TOKEN` or `ANTHROPIC_API_KEY` in the environment. `LEVELS_CPUS` and
`LEVELS_MEMORY` set the containers' limits (default 3 CPUs and 7g).
"""

import argparse
import datetime as dt
import json
import os
import re
import subprocess
import sys
import threading
import time
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).parent))
from cells import CELLS, theorem_name  # noqa: E402
from prompt import prompt  # noqa: E402

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
MODEL = "claude-opus-5-5"
# The credentials Claude Code may use; those set in the environment are passed on.
CREDENTIALS = ["CLAUDE_CODE_OAUTH_TOKEN", "ANTHROPIC_API_KEY"]
CPUS = os.environ.get("LEVELS_CPUS", "3")
MEMORY = os.environ.get("LEVELS_MEMORY", "7g")
PROXY_IMAGE = "lean-batfish/levels-proxy"
NETWORK = "levels-internal"
PROXY = "levels-proxy"
TOOLS = "Bash,Read,Edit,Write,Glob,Grep"
# Seconds a container may stay up after the agent ended its turn before it is stopped. Claude Code calls the agent again
# when a command it left in the background ends, such as a build of its solution: a turn's end is final only if nothing
# follows. (60 s until 2026-12-29, when it cut off a trial that waited for its build.)
IDLE = 3000
ENV = {
    "HTTPS_PROXY": f"http://{PROXY}:8888",
    "HTTP_PROXY": f"http://{PROXY}:8888",
    "NO_PROXY": "localhost,127.0.0.1",
    "DISABLE_AUTOUPDATER": "1",
    "DISABLE_TELEMETRY": "1",
    "DISABLE_ERROR_REPORTING": "1",
    "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC": "1",
}


def now() -> str:
    return dt.datetime.now().astimezone().isoformat(timespec="seconds")


def sh(*args: str, check: bool = True, **kw) -> subprocess.CompletedProcess:
    return subprocess.run(args, check=check, text=True, capture_output=True, **kw)


def ensure_network() -> None:
    """The internal network and the proxy, which also joins the default bridge."""
    if sh("docker", "network", "inspect", NETWORK, check=False).returncode:
        sh("docker", "network", "create", "--internal", NETWORK)
    running = sh("docker", "ps", "-q", "-f", f"name=^{PROXY}$").stdout.strip()
    if not running:
        sh("docker", "rm", "-f", PROXY, check=False)
        sh("docker", "run", "-d", "--name", PROXY, "--network", "bridge", PROXY_IMAGE)
        sh("docker", "network", "connect", NETWORK, PROXY)


def image(cell: str) -> str:
    return f"lean-batfish/levels:{cell.lower()}"


def agent_command(container: str, cell: str) -> list[str]:
    """The agent's container. The prompt goes to Claude Code on stdin, not as an argument, so
    that it is not in the CLI's command line: a `pgrep -f`/`pkill -f` pattern taken from the
    prompt (such as `lake build experiments`) would otherwise match the CLI and kill it."""
    cmd = ["docker", "run", "-i", "--name", container, "--network", NETWORK,
           "--memory", MEMORY, "--cpus", CPUS]
    for name in CREDENTIALS:
        if os.environ.get(name):
            cmd += ["-e", name]
    for k, v in ENV.items():
        cmd += ["-e", f"{k}={v}"]
    cmd += [image(cell),
            "claude", "-p", "--model", MODEL,
            "--output-format", "stream-json", "--verbose",
            "--dangerously-skip-permissions", "--tools", TOOLS,
            "--strict-mcp-config", "--disable-slash-commands"]
    return cmd


def grade_command(cell: str, run_dir: Path) -> list[str]:
    script = "cp -R /in/. solution/ && ./check.sh"  # `solution/` is empty in the image
    return ["docker", "run", "--rm", "--network", "none", "--memory", MEMORY, "--cpus", CPUS,
            "-v", f"{run_dir}:/in:ro", image(cell), "bash", "-c", script]


class Usage:
    """Token counts of the stream, per message id (a message's events repeat its usage)."""

    def __init__(self) -> None:
        self.messages: dict[str, dict] = {}
        self.tool_calls = 0
        self.lake_builds = 0
        self.check_calls = 0
        self.result: dict | None = None
        self.result_time: float | None = None

    def add(self, event: dict) -> None:
        if event.get("type") == "assistant":
            self.result_time = None  # the agent goes on after a turn that had ended
            msg = event.get("message", {})
            if msg.get("id") and msg.get("usage"):
                self.messages[msg["id"]] = msg["usage"]
            for block in msg.get("content", []):
                if block.get("type") == "tool_use":
                    self.tool_calls += 1
                    command = str(block.get("input", {}).get("command", ""))
                    self.lake_builds += command.count("lake build")
                    self.check_calls += command.count("check.sh")
        elif event.get("type") == "result":
            self.result = event
            self.result_time = time.monotonic()

    def totals(self) -> dict:
        keys = ["input_tokens", "output_tokens", "cache_creation_input_tokens",
                "cache_read_input_tokens"]
        return {k: sum(u.get(k, 0) or 0 for u in self.messages.values()) for k in keys}

    def budget_tokens(self) -> int:
        """Tokens counted against K: everything but cache reads."""
        t = self.totals()
        return t["input_tokens"] + t["output_tokens"] + t["cache_creation_input_tokens"]


class UsageLimit(Exception):
    """The account's usage limit stopped the agent: the trial says nothing about the task. It
    is set aside in `results/aborted/` and run again after the limit resets."""

    def __init__(self, tid: str, message: str):
        super().__init__(f"{tid}: {message}")
        self.message = message


def usage_limited(result: dict | None) -> bool:
    return bool(result) and (result.get("api_error") == "usage_limit_reached"
                             or result.get("api_error_status") == 429)


def set_aside(tid: str, why: str) -> Path:
    """Move a trial's results and solution to `results/aborted/<id>-<UTC time>/`."""
    stamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M")
    dest = EXP / "results" / "aborted" / f"{tid}-{stamp}"
    dest.mkdir(parents=True)
    for src, name in ((EXP / "results" / tid, "results"), (EXP / "runs" / tid, "run")):
        if src.exists():
            src.rename(dest / name)
    (dest / "why.txt").write_text(why + "\n")
    return dest


def trial_id(cell: str, rep: int) -> str:
    return f"{cell}-{rep}"


def run(cell: str, rep: int, hours: float, tokens: int) -> dict:
    tid = trial_id(cell, rep)
    out = EXP / "results" / tid
    run_dir = EXP / "runs" / tid
    if (out / "meta.json").exists():
        raise SystemExit(f"{tid} already ran ({out / 'meta.json'})")
    out.mkdir(parents=True, exist_ok=True)
    container = f"levels-{tid.lower()}"
    text = prompt(cell, hours)
    cmd = agent_command(container, cell)
    (out / "prompt.txt").write_text(text)
    ensure_network()
    sh("docker", "rm", "-f", container, check=False)

    meta = {"id": tid, "cell": cell, "repetition": rep, "model": MODEL, "theorem": theorem_name(cell),
            "limit_hours": hours, "limit_tokens": tokens, "cpus": CPUS, "memory": MEMORY,
            "image_id": sh("docker", "image", "inspect", "-f", "{{.Id}}", image(cell)).stdout.strip()}
    usage = Usage()
    stop_reason = None
    start = time.monotonic()
    meta["start"] = now()
    print(f"[{meta['start']}] start {tid}", flush=True)
    with open(out / "transcript.jsonl", "w") as transcript, open(out / "stderr.log", "w") as err:
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=err, text=True,
                                stdin=subprocess.PIPE)
        assert proc.stdin
        proc.stdin.write(text)
        proc.stdin.close()

        def watchdog() -> None:
            nonlocal stop_reason
            while proc.poll() is None:
                if time.monotonic() - start > hours * 3600:
                    stop_reason = "time limit"
                elif usage.budget_tokens() > tokens:
                    stop_reason = "token limit"
                elif usage.result_time and time.monotonic() - usage.result_time > IDLE:
                    # The agent has given its final answer, but a background command it
                    # started keeps Claude Code from exiting.
                    stop_reason = "agent stopped (container stopped after its final result)"
                if stop_reason:
                    sh("docker", "stop", "-t", "20", container, check=False)
                    return
                time.sleep(10)

        threading.Thread(target=watchdog, daemon=True).start()
        assert proc.stdout
        for line in proc.stdout:
            transcript.write(line)
            transcript.flush()
            try:
                usage.add(json.loads(line))
            except json.JSONDecodeError:
                pass
        code = proc.wait()
    meta["end"] = now()
    meta["wall_seconds"] = round(time.monotonic() - start)
    if usage.result_time:
        meta["result_seconds"] = round(usage.result_time - start)
    meta["exit_code"] = code
    meta["stop_reason"] = stop_reason or ("agent stopped" if code == 0 else f"exit {code}")
    # The stream repeats a message's usage while it is generated; the final report is exact.
    meta["tokens"] = usage.totals()
    if usage.result and usage.result.get("usage"):
        meta["tokens"] = {k: usage.result["usage"].get(k, 0) for k in meta["tokens"]}
    # The result's `usage` can cover only the session's last turn; `modelUsage` totals the session.
    model_usage = (usage.result or {}).get("modelUsage") or {}
    if model_usage:
        names = {"input_tokens": "inputTokens", "output_tokens": "outputTokens",
                 "cache_creation_input_tokens": "cacheCreationInputTokens",
                 "cache_read_input_tokens": "cacheReadInputTokens"}
        meta["tokens"] = {t: sum(m.get(v, 0) or 0 for m in model_usage.values())
                          for t, v in names.items()}
    meta["tool_calls"] = usage.tool_calls
    meta["lake_build_calls"] = usage.lake_builds
    meta["check_calls"] = usage.check_calls
    if usage.result:
        meta["result"] = {k: usage.result.get(k) for k in
                          ("subtype", "is_error", "num_turns", "duration_ms",
                           "duration_api_ms", "total_cost_usd", "usage")}
        meta["final_message"] = str(usage.result.get("result", ""))[-4000:]

    if usage_limited(usage.result):
        sh("docker", "rm", "-f", container, check=False)
        msg = str(usage.result.get("result", "usage limit reached"))
        dest = set_aside(tid, f"{now()} usage limit after {meta['wall_seconds']} s: {msg}")
        print(f"[{now()}] usage limit {tid}: {msg}; set aside in {dest}", flush=True)
        raise UsageLimit(tid, msg)

    # Collect the agent's folder; nothing else leaves the container.
    if run_dir.exists():
        subprocess.run(["rm", "-rf", str(run_dir)], check=True)
    run_dir.parent.mkdir(parents=True, exist_ok=True)
    cp = sh("docker", "cp", f"{container}:/work/solution",
            str(run_dir), check=False)
    meta["collected"] = cp.returncode == 0
    sh("docker", "rm", "-f", container, check=False)
    print(f"[{now()}] agent done {tid}: {meta['stop_reason']}, {meta['wall_seconds']} s", flush=True)

    # Grade in a pristine container.
    if meta["collected"] and (run_dir / "Solution.lean").exists():
        g = grade_command(cell, run_dir)
        t0 = time.monotonic()
        try:
            r = subprocess.run(g, text=True, capture_output=True, timeout=3 * 3600)
            (out / "check.log").write_text(r.stdout + "\n--- stderr ---\n" + r.stderr)
            meta["accepted"] = r.returncode == 0 and "Your solution is okay!" in r.stdout
            meta["check_exit_code"] = r.returncode
            if proved := re.search(r"^checking (\w+)$", r.stdout, flags=re.M):
                meta["theorem"] = proved[1]
        except subprocess.TimeoutExpired:
            meta["accepted"] = False
            meta["check_exit_code"] = "timeout"
        meta["check_seconds"] = round(time.monotonic() - t0)
    else:
        meta["accepted"] = False
        meta["check_exit_code"] = "no Solution.lean"
    (out / "meta.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(f"[{now()}] graded {tid}: accepted={meta['accepted']}", flush=True)
    return meta


def require_credentials() -> None:
    if not any(os.environ.get(name) for name in CREDENTIALS):
        raise SystemExit("set " + " or ".join(CREDENTIALS))


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("cell", choices=CELLS)
    ap.add_argument("repetition", type=int)
    ap.add_argument("--hours", type=float, default=3)
    ap.add_argument("--tokens", type=int, default=40_000_000)
    a = ap.parse_args()
    require_credentials()
    run(a.cell, a.repetition, a.hours, a.tokens)


if __name__ == "__main__":
    main()
