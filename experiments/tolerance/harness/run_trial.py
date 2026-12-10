#!/usr/bin/env python3
"""Run one trial of the fault-tolerance agent experiment, then grade it.

    run_trial.py <model> <group> <assignment> <k> [--hours T] [--tokens K] [--prefix P]

The agent (Claude Code, headless) runs in a fresh container of its group's image, on a Docker
network without a route out; the allowlist proxy is its only way to the internet. The trial
ends when the agent stops, at T hours, or at K tokens. Then the agent's folder is copied out
to `runs/<id>/` and graded in another fresh container of the same image, without network.

Writes `results/<id>/`: `prompt.txt`, `command.txt`, `transcript.jsonl` (the agent's stream),
`stderr.log`, `check.log`, `meta.json`, and `load.jsonl` (every minute: the container's CPU and
memory from `docker stats`, and the host's load average, to show interference). `meta.json`
records the `tolerance` the solution defines next to the one the assignment's generator
computes (`answers.json`, which no agent sees).

Needs `CLAUDE_CODE_OAUTH_TOKEN` or `ANTHROPIC_API_KEY` in the environment. `FT_CPUS` and
`FT_MEMORY` set the containers' limits (default 6 CPUs and 20g).
"""

import argparse
import datetime as dt
import json
import os
import re
import shlex
import subprocess
import sys
import threading
import time
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).parent))
from prompt import ASSIGNMENTS, SIZES, TRIAL, namespace, prompt  # noqa: E402

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
MODELS = {"opus": "claude-opus-5-5", "sonnet": "claude-sonnet-5-5"}
IMAGES = {"A": "lean-batfish/tol-group-a", "B": "lean-batfish/tol-group-b",
          "C": "lean-batfish/tol-group-c"}
# The credentials Claude Code may use; those set in the environment are passed on.
CREDENTIALS = ["CLAUDE_CODE_OAUTH_TOKEN", "ANTHROPIC_API_KEY"]
CPUS = os.environ.get("FT_CPUS", "6")
MEMORY = os.environ.get("FT_MEMORY", "20g")
PROXY_IMAGE = "lean-batfish/ft-proxy"
NETWORK = "ft-internal"
PROXY = "ft-proxy"
TOOLS = "Bash,Read,Edit,Write,Glob,Grep"
# Seconds a container may stay up after the agent's final result before it is stopped.
IDLE = 60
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


def agent_command(container: str, model: str, group: str) -> list[str]:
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
    cmd += [IMAGES[group],
            "claude", "-p", "--model", MODELS[model],
            "--output-format", "stream-json", "--verbose",
            "--dangerously-skip-permissions", "--tools", TOOLS,
            "--strict-mcp-config", "--disable-slash-commands"]
    return cmd


def grade_command(group: str, run_dir: Path, assignment: str, k: int) -> list[str]:
    script = (f"cp -R /in experiments/tolerance/runs/{TRIAL} && "
              f"./check.sh {TRIAL} {assignment} {k}")
    return ["docker", "run", "--rm", "--network", "none", "--memory", MEMORY, "--cpus", CPUS,
            "-v", f"{run_dir}:/in:ro", IMAGES[group], "bash", "-c", script]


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


def trial_id(model: str, group: str, assignment: str, k: int, prefix: str = "") -> str:
    return f"{prefix}{model}-{group}-{assignment}-K{k}"


def expected(assignment: str, k: int) -> int | None:
    """The fault tolerance the generator computes for the network."""
    answers = EXP / "answers.json"
    if not answers.exists():
        return None
    return json.loads(answers.read_text()).get(f"{assignment}/k{k}", {}).get("tolerance")


def run(model: str, group: str, assignment: str, k: int, hours: float, tokens: int,
        prefix: str = "") -> dict:
    if k not in ASSIGNMENTS[assignment]:
        raise SystemExit(f"no fat tree with {k} pods under the assignment {assignment}")
    tid = trial_id(model, group, assignment, k, prefix)
    out = EXP / "results" / tid
    run_dir = EXP / "runs" / tid
    if (out / "meta.json").exists():
        raise SystemExit(f"{tid} already ran ({out / 'meta.json'})")
    out.mkdir(parents=True, exist_ok=True)
    container = f"tol-{tid.lower()}"
    text = prompt(group, assignment, k, hours)
    cmd = agent_command(container, model, group)
    (out / "prompt.txt").write_text(text)
    (out / "command.txt").write_text(shlex.join(cmd) + " < prompt.txt\n")
    ensure_network()
    sh("docker", "rm", "-f", container, check=False)

    meta = {"id": tid, "model": MODELS[model], "group": group, "assignment": assignment, "k": k,
            "namespace": namespace(assignment, k), "limit_hours": hours,
            "limit_tokens": tokens,
            "image": IMAGES[group], "cpus": CPUS, "memory": MEMORY,
            "image_id": sh("docker", "image", "inspect", "-f", "{{.Id}}", IMAGES[group]).stdout.strip()}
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

        load = open(out / "load.jsonl", "w")

        def sample() -> None:
            st = sh("docker", "stats", "--no-stream", "--format", "{{json .}}", container,
                    check=False).stdout.strip()
            rec = {"time": now(), "seconds": round(time.monotonic() - start),
                   "host_loadavg": [round(x, 2) for x in os.getloadavg()]}
            try:
                rec["container"] = json.loads(st) if st else None
            except json.JSONDecodeError:
                rec["container"] = st
            try:
                load.write(json.dumps(rec) + "\n")
                load.flush()
            except ValueError:  # closed when the agent stopped
                pass

        def watchdog() -> None:
            nonlocal stop_reason
            ticks = 0
            while proc.poll() is None:
                if ticks % 6 == 0:
                    sample()
                ticks += 1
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
        load.close()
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
    meta["tool_calls"] = usage.tool_calls
    meta["lake_build_calls"] = usage.lake_builds
    meta["check_calls"] = usage.check_calls
    if usage.result:
        meta["result"] = {k: usage.result.get(k) for k in
                          ("subtype", "is_error", "num_turns", "duration_ms",
                           "duration_api_ms", "total_cost_usd", "usage")}
        meta["final_message"] = str(usage.result.get("result", ""))[-4000:]

    # Collect the agent's folder; nothing else leaves the container.
    if run_dir.exists():
        subprocess.run(["rm", "-rf", str(run_dir)], check=True)
    run_dir.parent.mkdir(parents=True, exist_ok=True)
    cp = sh("docker", "cp", f"{container}:/work/experiments/tolerance/runs/{TRIAL}",
            str(run_dir), check=False)
    meta["collected"] = cp.returncode == 0
    sh("docker", "rm", "-f", container, check=False)
    print(f"[{now()}] agent done {tid}: {meta['stop_reason']}, {meta['wall_seconds']} s", flush=True)

    # Grade in a pristine container.
    if meta["collected"] and (run_dir / "Solution.lean").exists():
        g = grade_command(group, run_dir, assignment, k)
        (out / "command.txt").open("a").write(shlex.join(g) + "\n")
        t0 = time.monotonic()
        try:
            r = subprocess.run(g, text=True, capture_output=True, timeout=3 * 3600)
            (out / "check.log").write_text(r.stdout + "\n--- stderr ---\n" + r.stderr)
            meta["accepted"] = r.returncode == 0 and "Your solution is okay!" in r.stdout
            meta["check_exit_code"] = r.returncode
            # The number the solution defines, as `value.sh` prints it.
            value = re.search(r"^tolerance = (\d+)$", r.stdout, re.M)
            meta["tolerance"] = int(value.group(1)) if value else None
            meta["expected_tolerance"] = expected(assignment, k)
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
    ap.add_argument("model", choices=MODELS)
    ap.add_argument("group", choices=IMAGES)
    ap.add_argument("assignment", choices=ASSIGNMENTS)
    ap.add_argument("k", type=int, choices=SIZES)
    ap.add_argument("--hours", type=float, default=3)
    ap.add_argument("--tokens", type=int, default=40_000_000)
    ap.add_argument("--prefix", default="", help="prefix of the trial id, e.g. pilot-")
    a = ap.parse_args()
    require_credentials()
    run(a.model, a.group, a.assignment, a.k, a.hours, a.tokens, a.prefix)


if __name__ == "__main__":
    main()
