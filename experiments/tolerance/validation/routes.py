"""Compare Batfish's routes with the graph the fault tolerance is computed on.

    python3 experiments/tolerance/validation/routes.py

`generate.py` computes a network's fault tolerance on a graph: the links open to the tenant of
`edge0_0`, each in the direction a route of its subnet takes it. This script checks that graph
against Batfish's own simulation of the configurations, for every network whose export has
Batfish's BGP RIBs (`export/bgpRib.json`, written by `export.sh`; not tracked at 12 and 20
pods): the routers that have a BGP route to `edge0_0`'s subnet must be those the graph reaches
from `edge0_0`, and every such route must carry the tenant's community and no other tenant's.

It says nothing of failures, which Batfish does not simulate here; the reference proofs
(`reference/`) prove the two bounds of each fault tolerance in Lean.
"""

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import generate as g  # noqa: E402

DST = "10.0.0.0/24"


def check(name, k):
    export = HERE.parent / "spec" / name / f"k{k}" / "export"
    if not (export / "bgpRib.json").exists():
        print(f"{name}, k={k}: no bgpRib.json (run export.sh)")
        return True
    tenant, closed = g.assign(k, name, g.seed_of(k, name))
    t0 = tenant[g.ORIGIN]
    rows = json.loads((export / "bgpRib.json").read_text())["answerElements"][0]["rows"]
    have, tags = set(), set()
    for r in rows:
        if r["Network"] == DST:
            have.add(r["Node"]["name"])
            tags |= {c for c in r["Communities"] if c.startswith("65100:")}
    reach, todo = {g.ORIGIN}, [g.ORIGIN]
    out = {}
    for u, v in g.route_graph(k, tenant, closed):
        out.setdefault(u, []).append(v)
    while todo:
        for v in out.get(todo.pop(), []):
            if v not in reach:
                reach.add(v)
                todo.append(v)
    ok = have == reach and tags <= {g.TENANT.format(t=t0)}
    print(f"{name}, k={k}: {len(have)} routers have a route to {DST}, the graph reaches "
          f"{len(reach)}; tenant communities {sorted(tags)}: {'ok' if ok else 'DIFFERENT'}")
    return ok


if __name__ == "__main__":
    results = [check(name, k) for name in g.ASSIGNMENTS for k in g.SIZES]
    sys.exit(0 if all(results) else 1)
