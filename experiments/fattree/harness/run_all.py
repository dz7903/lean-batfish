#!/usr/bin/env python3
"""Run the trials one at a time.

The design: group (A, B, C) × policy (plain, guarded, open, irregular) × property (R, RF, V,
VF) × size (4, 12, 20; also 40 under `guarded` and `plain`), smallest size first, then policy by policy,
the order of the groups in each cell drawn once with a fixed seed. A cell at a larger size is
skipped when every group run failed it at the smaller size of the same policy. Trials that
already have `results/<id>/meta.json` are skipped, so the script can be restarted.

    run_all.py [--groups A,B,C] [--policies plain,open] [--properties R,RF] [--sizes 4,12]
               [--models opus] [--hours T] [--tokens K] [--prefix P] [--dry-run]

`--groups`, `--policies`, `--properties` (short names R, RF, V, VF) and `--sizes` keep only the
given ones, in the design's order. `--prefix` goes before the trial ids (for a pilot or a repetition:
`--prefix pilot-`, `--prefix run2-`).
"""

import argparse
import json
import random
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).parent))
from prompt import GROUPS, POLICIES, SIZES  # noqa: E402
from run_trial import EXP, require_credentials, run, trial_id  # noqa: E402

PROPERTIES = ["Reach", "ReachDespiteFailures", "ValleyFree", "ValleyFreeDespiteFailures"]
SHORT = {"R": "Reach", "RF": "ReachDespiteFailures", "V": "ValleyFree",
         "VF": "ValleyFreeDespiteFailures"}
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


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--groups", default="A,B,C")
    ap.add_argument("--policies", default=",".join(POLICIES))
    ap.add_argument("--properties", default="R,RF,V,VF")
    ap.add_argument("--sizes", default=",".join(map(str, SIZES)))
    ap.add_argument("--models", default="opus")
    ap.add_argument("--hours", type=float, default=3)
    ap.add_argument("--tokens", type=int, default=40_000_000)
    ap.add_argument("--prefix", default="")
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
    for model, group, policy, k, name in trials:
        tid = trial_id(model, group, policy, k, name, a.prefix)
        if meta(tid) is not None:
            print(f"skip {tid}: already ran", flush=True)
            continue
        if failed_below(model, policy, k, name, a.prefix, groups):
            print(f"skip {tid}: the groups failed {name} at the smaller size", flush=True)
            continue
        if a.dry_run:
            print(tid)
            continue
        m = run(model, group, policy, k, name, a.hours, a.tokens, a.prefix)
        print(json.dumps({key: m.get(key) for key in
                          ("id", "wall_seconds", "stop_reason", "accepted")}), flush=True)


if __name__ == "__main__":
    main()
