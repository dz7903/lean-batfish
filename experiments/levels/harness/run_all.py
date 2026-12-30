#!/usr/bin/env python3
"""Run the trials, a few at a time: every cell once, then every cell again. Trials that already have
`results/<id>/meta.json` are skipped, so the script can be restarted. When the account's usage limit
stops a trial, it is set aside in `results/aborted/` and run again an hour later.

    run_all.py [--cells 2x1,4x4] [--repetitions 3] [--parallel 3] [--hours T] [--tokens K] [--dry-run]
"""

import argparse
import sys
import time
import traceback
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).parent))
from cells import CELLS  # noqa: E402
from run_trial import EXP, UsageLimit, ensure_network, now, require_credentials, run, trial_id  # noqa: E402


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cells", default=",".join(CELLS))
    ap.add_argument("--repetitions", type=int, default=3)
    ap.add_argument("--parallel", type=int, default=3)
    ap.add_argument("--hours", type=float, default=3)
    ap.add_argument("--tokens", type=int, default=40_000_000)
    ap.add_argument("--dry-run", action="store_true")
    a = ap.parse_args()
    trials = [(c, r) for r in range(1, a.repetitions + 1) for c in a.cells.split(",")
              if not (EXP / "results" / trial_id(c, r) / "meta.json").exists()]
    if a.dry_run:
        print(*(trial_id(*t) for t in trials), sep="\n")
        return
    require_credentials()
    ensure_network()

    def one(t: tuple[str, int]) -> None:
        while True:
            try:
                run(*t, a.hours, a.tokens)
                return
            except UsageLimit:
                print(f"[{now()}] {trial_id(*t)} waits an hour for the usage limit", flush=True)
                time.sleep(3600)
            except Exception:
                traceback.print_exc()
                return

    with ThreadPoolExecutor(a.parallel) as pool:
        list(pool.map(one, trials))
    print(f"[{now()}] all trials finished", flush=True)


if __name__ == "__main__":
    main()
