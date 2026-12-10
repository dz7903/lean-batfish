#!/usr/bin/env python3
"""Run the trials one at a time.

The design: group (A, B, C) × assignment (light, heavy) × size (4, 12, 20), smallest size
first, then assignment by assignment, the order of the groups in each cell drawn once with a
fixed seed. A cell at a larger size is skipped when every group run failed at the smaller size
of the same assignment. Trials that already have `results/<id>/meta.json` are skipped, so the
script can be restarted.

    run_all.py [--groups A,B,C] [--assignments light,heavy] [--sizes 4,12] [--models opus]
               [--hours T] [--tokens K] [--prefix P] [--dry-run]

`--groups`, `--assignments` and `--sizes` keep only the given ones, in the design's order.
`--prefix` goes before the trial ids (for a pilot or a repetition: `--prefix pilot-`,
`--prefix run2-`).
"""

import argparse
import json
import random
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).parent))
from prompt import ASSIGNMENTS, GROUPS, SIZES  # noqa: E402
from run_trial import EXP, require_credentials, run, trial_id  # noqa: E402

SEED = 20261209


def schedule(models: list[str], cells: list[tuple[str, int]],
             groups: list[str]) -> list[tuple[str, str, str, int]]:
    """The trials in order. The order of the groups in a cell is drawn among all three and
    then restricted, so that it does not depend on which groups run."""
    rng = random.Random(SEED)
    order = []
    for model in models:
        for assignment, k in cells:
            drawn = sorted(GROUPS)
            rng.shuffle(drawn)
            order += [(model, g, assignment, k) for g in drawn if g in groups]
    return order


def meta(tid: str) -> dict | None:
    p = EXP / "results" / tid / "meta.json"
    return json.loads(p.read_text()) if p.exists() else None


def failed_below(model: str, assignment: str, k: int, prefix: str, groups: list[str]) -> bool:
    """The groups ran the next smaller size of the assignment and none was accepted."""
    smaller = [s for s in SIZES if s < k]
    if not smaller:
        return False
    ms = [meta(trial_id(model, g, assignment, smaller[-1], prefix)) for g in groups]
    return all(m is not None and not m.get("accepted") for m in ms)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--groups", default="A,B,C")
    ap.add_argument("--assignments", default=",".join(ASSIGNMENTS))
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
    assignments = a.assignments.split(",")
    if set(assignments) - set(ASSIGNMENTS):
        raise SystemExit(f"unknown assignment among {assignments}")
    sizes = {int(k) for k in a.sizes.split(",")}
    cells = [(assignment, k) for k in SIZES for assignment in ASSIGNMENTS
             if k in ASSIGNMENTS[assignment]]
    trials = [t for t in schedule(a.models.split(","), cells, groups)
              if t[2] in assignments and t[3] in sizes]
    if not a.dry_run:
        require_credentials()
    for model, group, assignment, k in trials:
        tid = trial_id(model, group, assignment, k, a.prefix)
        if meta(tid) is not None:
            print(f"skip {tid}: already ran", flush=True)
            continue
        if failed_below(model, assignment, k, a.prefix, groups):
            print(f"skip {tid}: the groups failed at the smaller size", flush=True)
            continue
        if a.dry_run:
            print(tid)
            continue
        m = run(model, group, assignment, k, a.hours, a.tokens, a.prefix)
        print(json.dumps({key: m.get(key) for key in
                          ("id", "wall_seconds", "stop_reason", "accepted", "tolerance",
                           "expected_tolerance")}), flush=True)


if __name__ == "__main__":
    main()
