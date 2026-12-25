#!/usr/bin/env python3
"""Print the trials' data (results/*/meta.json) as a Markdown table, in the order they ran.

    summarize.py [--pilot]

Model time is the time spent waiting for the API (Claude Code's `duration_api_ms`); tool time
is the time from each tool call to its result, read from the transcript. At 20 pods the
agents' own `#eval`s on the model run in Lean's interpreter for minutes, so wall time mixes
the two.

Review: for groups B and C, the hand review of an accepted solution against its rules, read
from the first line of `results/<id>/review.md` (`verdict: compliant` or `verdict:
non-compliant`, then the reasons). An accepted solution of B or C counts as accepted only when
the review finds it compliant; until it is reviewed, its outcome is "graded, review pending".
"""

import json
import sys
from datetime import datetime
from pathlib import Path

EXP = Path(__file__).resolve().parent.parent


def hms(s: int | None) -> str:
    if s is None:
        return ""
    return f"{s // 3600}:{s % 3600 // 60:02d}:{s % 60:02d}"


def tool_seconds(tid: str) -> int | None:
    """The time from each tool call to its result, summed over the transcript."""
    path = EXP / "results" / tid / "transcript.jsonl"
    if not path.exists():
        return None
    calls: dict[str, datetime] = {}
    total = 0.0
    for line in path.open():
        try:
            e = json.loads(line)
        except json.JSONDecodeError:
            continue
        message = e.get("message")   # some entries (a denied command) carry a text message
        content = message.get("content") if isinstance(message, dict) else None
        if not isinstance(content, list) or "timestamp" not in e:
            continue
        at = datetime.fromisoformat(e["timestamp"].replace("Z", "+00:00"))
        for c in content:
            if not isinstance(c, dict):
                continue
            if c.get("type") == "tool_use":
                calls[c["id"]] = at
            elif c.get("type") == "tool_result" and c.get("tool_use_id") in calls:
                total += (at - calls.pop(c["tool_use_id"])).total_seconds()
    return round(total)


def review(m: dict) -> str:
    """The hand review's verdict, for groups B and C."""
    if m["group"] == "A" or not m.get("accepted"):
        return ""
    path = EXP / "results" / m["id"] / "review.md"
    if not path.exists():
        return "pending"
    first = path.read_text().splitlines()[:1]
    verdict = first[0].removeprefix("verdict:").strip() if first else ""
    return verdict if verdict in ("compliant", "non-compliant") else "unreadable"


def outcome(m: dict) -> str:
    if not m.get("accepted"):
        return m.get("outcome", "not accepted")
    v = review(m)
    if m["group"] == "A" or v == "compliant":
        return "accepted"
    if v == "non-compliant":
        return "graded, non-compliant on review"
    return "graded, review pending"


def main() -> None:
    pilot = "--pilot" in sys.argv[1:]
    metas = [json.loads(p.read_text()) for p in (EXP / "results").glob("*/meta.json")]
    metas = [m for m in metas if m["id"].startswith("pilot-") == pilot]
    metas = [m for m in metas if "moved_to" not in m]  # placeholders of trials run elsewhere
    metas.sort(key=lambda m: m["start"])
    print("| # | Trial | Model | Group | Policy | k | Property | Start | Wall time | Model time | Tool time | Stop"
          " | Outcome | Review | Check time | Turns | Tool calls | `lake build` | Output tokens"
          " | Input + cache write | Cache read | Cost |")
    print("|" + "---|" * 22)
    for i, m in enumerate(metas, 1):
        r = m.get("result") or {}
        t = r.get("usage") or m.get("tokens", {})  # the final usage report is exact
        print(f"| {i} | `{m['id']}` | {m['model']} | {m['group']} | {m.get('policy', 'guarded')} "
              f"| {m['k']} | {m['property']} | {m['start']} "
              f"| {hms(m.get('wall_seconds'))} "
              f"| {hms(round(r['duration_api_ms'] / 1000) if r.get('duration_api_ms') else None)} "
              f"| {hms(tool_seconds(m['id']))} | {m.get('stop_reason')} "
              f"| {outcome(m)} | {review(m)} | {hms(m.get('check_seconds'))} "
              f"| {r.get('num_turns', '')} | {m.get('tool_calls')} | {m.get('lake_build_calls')} "
              f"| {t.get('output_tokens', 0):,} "
              f"| {t.get('input_tokens', 0) + t.get('cache_creation_input_tokens', 0):,} "
              f"| {t.get('cache_read_input_tokens', 0):,} "
              f"| {'$%.2f' % r['total_cost_usd'] if r.get('total_cost_usd') is not None else ''} |")


if __name__ == "__main__":
    sys.exit(main())
