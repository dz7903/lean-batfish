#!/usr/bin/env python3
"""The trials' data as a Markdown table, or one trial's transcript in short.

    summarize.py                table of all finished trials
    summarize.py <id> [N]       what the agent said and ran, each entry cut at N characters (default 600)
"""

import json
import re
import sys
from pathlib import Path

EXP = Path(__file__).resolve().parent.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).parent))
from cells import CELLS  # noqa: E402


def code_lines(folder: Path) -> int:
    n = 0
    for f in folder.rglob("*.lean"):
        text = re.sub(r"/-.*?-/", "", f.read_text(), flags=re.S)
        n += sum(1 for x in text.splitlines() if x.strip() and not x.strip().startswith("--"))
    return n


def table() -> None:
    print("| Trial | Accepted | Minutes | Output tokens | Cost ($) | Tool calls | Lean lines | Theorems | Evaluations |")
    print("| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    metas = [json.loads(p.read_text()) for p in (EXP / "results").glob("*/meta.json")]
    for m in sorted(metas, key=lambda m: (CELLS.index(m["cell"]), m["repetition"])):
        run = EXP / "runs" / m["id"]
        src = "\n".join(re.sub(r"/-.*?-/|--[^\n]*", "", f.read_text(), flags=re.S) for f in run.rglob("*.lean"))
        print(f"| {m['id']} | {'yes' if m['accepted'] else 'no'} | {m.get('result_seconds', m['wall_seconds']) / 60:.0f} "
              f"| {m['tokens']['output_tokens']:,} | {(m.get('result') or {}).get('total_cost_usd') or 0:.2f} "
              f"| {m['tool_calls']} | {code_lines(run)} "
              f"| {len(re.findall(r'^\s*(?:private |protected |@\[.*?\] ?)*(?:theorem|lemma)', src, flags=re.M))} "
              f"| {len(re.findall(r'native_decide', src))} |")


def transcript(tid: str, cut: int) -> None:
    def short(s: str) -> str:
        s = s.strip()
        return s if len(s) <= cut else s[:cut * 2 // 3] + " […] " + s[-cut // 3:]
    for line in (EXP / "results" / tid / "transcript.jsonl").open():
        e = json.loads(line)
        content = e.get("message", {}).get("content") if isinstance(e.get("message"), dict) else None
        if not isinstance(content, list):
            continue
        for b in content:
            if b.get("type") == "text":
                print("SAYS   ", short(b["text"]))
            elif b.get("type") == "thinking" and b.get("thinking"):
                print("THINKS ", short(b["thinking"]))
            elif b.get("type") == "tool_use":
                i = b["input"]
                print("RUNS   ", b["name"], short(i.get("command") or i.get("content") or i.get("new_string") or json.dumps(i)))
            elif b.get("type") == "tool_result":
                c = b.get("content")
                c = c if isinstance(c, str) else "\n".join(x.get("text", "") for x in c or [])
                print("GETS   ", short(c))


if __name__ == "__main__":
    if len(sys.argv) > 1:
        transcript(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 600)
    else:
        table()
