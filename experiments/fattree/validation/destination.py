"""Compare the simulator with Batfish on the destination prefix only, for fat trees too large
for the full differential test (`tools/difftest.py` needs every route; at 40 pods Batfish's
answers would take gigabytes).

    python experiments/fattree/validation/destination.py <k> <out dir> batfish   # needs Batfish
    python experiments/fattree/validation/destination.py <k> <out dir> sim

`batfish` uploads `spec/k<k>` and saves Batfish's routes, BGP RIB and FIB rows for 10.0.0.0/24
in `<out dir>`; `sim` runs `lean-batfish-sim answer --network 10.0.0.0/24` on the export and
compares its rows with them.
"""

import json
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DST = "10.0.0.0/24"
QUESTIONS = ["routes", "bgpRib", "fibs"]


def rows(answer: dict) -> Counter:
    table = answer["answerElements"][0]
    return Counter(json.dumps(r, sort_keys=True) for r in table.get("rows", []))


def batfish(snapshot: Path, out: Path) -> None:
    from pybatfish.client.session import Session

    bf = Session(host="localhost")
    bf.set_network(f"fattree-{snapshot.name}")
    with tempfile.TemporaryDirectory() as tmp:
        copy = Path(tmp) / snapshot.name
        shutil.copytree(snapshot, copy, ignore=shutil.ignore_patterns("*.lean", "export"))
        bf.init_snapshot(str(copy), name="s", overwrite=True)
    make = {"routes": lambda: bf.q.routes(network=DST), "bgpRib": lambda: bf.q.bgpRib(network=DST),
            "fibs": lambda: bf.q.fibs()}
    for q in QUESTIONS:
        t0 = time.time()
        answer = dict(make[q]().answer(snapshot="s"))
        table = answer["answerElements"][0]
        # `fibs` has no network parameter: keep the destination's rows.
        table["rows"] = [r for r in table.get("rows", []) if r.get("Network") == DST]
        (out / f"{q}.json").write_text(json.dumps(answer))
        print(f"{q}: {len(table['rows'])} rows ({time.time() - t0:.0f} s)", flush=True)
    bf.delete_network(f"fattree-{snapshot.name}")


def sim(snapshot: Path, out: Path) -> bool:
    t0 = time.time()
    run = subprocess.run([str(ROOT / ".lake/build/bin/lean-batfish-sim"), "answer", "--network", DST,
                          str(snapshot / "export"), *QUESTIONS], capture_output=True, text=True)
    print(f"simulator: {time.time() - t0:.0f} s", flush=True)
    answers = json.loads(run.stdout)
    ok = True
    for q in QUESTIONS:
        expected, actual = rows(json.loads((out / f"{q}.json").read_text())), rows(answers[q])
        missing, extra = expected - actual, actual - expected
        ok &= not missing and not extra
        print(f"{q}: {sum(expected.values())} rows, "
              + ("match" if not missing and not extra
                 else f"-{sum(missing.values())} +{sum(extra.values())}"), flush=True)
    return ok


def main() -> None:
    k, out, step = int(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
    snapshot = ROOT / "experiments" / "fattree" / "spec" / f"k{k}"
    out.mkdir(parents=True, exist_ok=True)
    if step == "batfish":
        batfish(snapshot, out)
    else:
        sys.exit(0 if sim(snapshot, out) else 1)


if __name__ == "__main__":
    main()
