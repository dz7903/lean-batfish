#!/usr/bin/env python3
"""Run the trials one at a time.

The design: group (A, B, C) × property (ExternalRoute: X, ExternalRouteDespiteFailures: XF)
× size (4, 20, 40) of the network `exits`, smallest size first, the order of the groups in each
cell drawn once with a fixed seed. A cell at a larger size is
skipped when every group run failed it at the smaller size of the same policy. Trials that
already have `results/<id>/meta.json` are skipped, so the script can be restarted. A trial
stopped by the account's usage limit is set aside in `results/aborted/` and run again once the
limit resets.

    run_all.py [--groups A,B,C] [--properties X,XF] [--sizes 4,20]
               [--models opus] [--hours T] [--tokens K] [--prefix P] [--dry-run]

`--groups`, `--properties` (short names) and `--sizes` keep only the
given ones, in the design's order. `--prefix` goes before the trial ids (for a pilot or a repetition:
`--prefix pilot-`, `--prefix run2-`).
"""

import argparse
import datetime as dt
import json
import random
import re
import subprocess
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).parent))
from prompt import GROUPS, POLICIES, SIZES  # noqa: E402
from run_trial import (EXP, STOP_WEEKLY, UsageLimit, WeeklyStop, now, require_credentials,  # noqa: E402
                       run, trial_id, weekly_exhausted, weekly_utilization)

PROPERTIES = ["ExternalRoute", "ExternalRouteDespiteFailures"]
SHORT = {"X": "ExternalRoute", "XF": "ExternalRouteDespiteFailures"}
SEED = 20261130


def schedule(models: list[str], cells: list[tuple[str, int, str]],
             groups: list[str]) -> list[tuple[str, str, str, int, str]]:
    """The trials in order. The order of the groups in a cell is drawn among all three and
    then restricted, so that it does not depend on which groups run."""
    rng = random.Random(SEED)
    order = []
    for model in models:
        for policy, k, name in cells:
            drawn = sorted(GROUPS)
            rng.shuffle(drawn)
            order += [(model, g, policy, k, name) for g in drawn if g in groups]
    return order


def meta(tid: str) -> dict | None:
    p = EXP / "results" / tid / "meta.json"
    return json.loads(p.read_text()) if p.exists() else None


def failed_below(model: str, policy: str, k: int, name: str, prefix: str,
                 groups: list[str]) -> bool:
    """The groups ran this property at the next smaller size and none was accepted."""
    smaller = [s for s in SIZES if s < k]
    if not smaller:
        return False
    ms = [meta(trial_id(model, g, policy, smaller[-1], name, prefix)) for g in groups]
    return all(m is not None and not m.get("accepted") for m in ms)


def reset_time(message: str) -> dt.datetime | None:
    """The reset time in a usage-limit message such as "resets Dec 14, 6am (UTC)"."""
    m = re.search(r"resets (\w{3}) (\d{1,2}), (\d{1,2})(?::(\d{2}))?\s*([ap]m) \(UTC\)", message)
    if not m:
        return None
    mon, day, hour, minute, ampm = m.groups()
    hour = int(hour) % 12 + (12 if ampm == "pm" else 0)
    t = dt.datetime.now(dt.timezone.utc)
    month = dt.datetime.strptime(mon, "%b").month
    r = t.replace(month=month, day=int(day), hour=hour, minute=int(minute or 0), second=0,
                  microsecond=0)
    if r < t - dt.timedelta(days=180):
        r = r.replace(year=r.year + 1)
    return r


def wait_for_reset(message: str) -> None:
    """Sleep until the usage limit resets (and 5 minutes more), or for an hour if the message
    gives no time or the time has passed."""
    t = dt.datetime.now(dt.timezone.utc)
    r = reset_time(message)
    until = r + dt.timedelta(minutes=5) if r and r > t else t + dt.timedelta(hours=1)
    print(f"[{now()}] waiting for the usage limit to reset, until {until.isoformat()}", flush=True)
    time.sleep(max(60.0, (until - t).total_seconds()))


def wait_for_unit(unit: str) -> None:
    """Sleep until the user service `unit` has ended (an ended transient unit is `inactive`)."""
    print(f"[{now()}] waiting for the service {unit} to end", flush=True)
    while subprocess.run(["systemctl", "--user", "is-active", "--quiet", unit]).returncode == 0:
        time.sleep(60)
    print(f"[{now()}] the service {unit} has ended", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--groups", default="A,B,C")
    ap.add_argument("--policies", default=",".join(POLICIES))
    ap.add_argument("--properties", default="X,XF")
    ap.add_argument("--sizes", default=",".join(map(str, SIZES)))
    ap.add_argument("--models", default="opus")
    ap.add_argument("--hours", type=float, default=3)
    ap.add_argument("--tokens", type=int, default=40_000_000)
    ap.add_argument("--prefix", default="")
    ap.add_argument("--no-skip", action="store_true",
                    help="run a size even if the groups failed the size below")
    ap.add_argument("--after", default="", help="start once this user service has ended")
    ap.add_argument("--dry-run", action="store_true")
    a = ap.parse_args()
    groups = a.groups.split(",")
    if set(groups) - set(GROUPS):
        raise SystemExit(f"unknown group among {groups}")
    policies = a.policies.split(",")
    if set(policies) - set(POLICIES):
        raise SystemExit(f"unknown policy among {policies}")
    keep = {SHORT[p] for p in a.properties.split(",")}
    sizes = {int(k) for k in a.sizes.split(",")}
    cells = [(policy, k, name) for k in SIZES for policy in POLICIES if k in POLICIES[policy]
             for name in PROPERTIES]
    trials = [t for t in schedule(a.models.split(","), cells, groups)
              if t[2] in policies and t[3] in sizes and t[4] in keep]
    if not a.dry_run:
        require_credentials()
        if a.after:
            wait_for_unit(a.after)
    for model, group, policy, k, name in trials:
        tid = trial_id(model, group, policy, k, name, a.prefix)
        if meta(tid) is not None:
            print(f"skip {tid}: already ran", flush=True)
            continue
        if not a.no_skip and failed_below(model, policy, k, name, a.prefix, groups):
            print(f"skip {tid}: the groups failed {name} at the smaller size", flush=True)
            continue
        if a.dry_run:
            print(tid)
            continue
        if weekly_exhausted():
            print(f"[{now()}] weekly usage {weekly_utilization()} reached {STOP_WEEKLY}: "
                  f"stopping before {tid}", flush=True)
            return
        while True:
            try:
                m = run(model, group, policy, k, name, a.hours, a.tokens, a.prefix)
                break
            except UsageLimit as e:
                if STOP_WEEKLY > 0:
                    print(f"[{now()}] usage limit with FT_STOP_WEEKLY set: stopping", flush=True)
                    return
                wait_for_reset(e.message)
            except WeeklyStop:
                print(f"[{now()}] weekly usage reached {STOP_WEEKLY}: stopping", flush=True)
                return
        print(json.dumps({key: m.get(key) for key in
                          ("id", "wall_seconds", "stop_reason", "accepted")}), flush=True)


if __name__ == "__main__":
    main()
