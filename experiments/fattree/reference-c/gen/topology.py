"""The topology of a fat tree, as the Lean model sees it.

    topology(k) -> dict(hosts=[...], senders=[[...], ...])

Router `i` of `FatTree.Guarded.K<k>.network` (the routers and their order are the same under every policy) has hostname `hosts[i]` and BGP sessions, in the order of
`bgpLinks`, with the routers `senders[i]`. Read by evaluating the model in Lean
(`lake env lean`), and cached in `cache/k<k>.json` next to this script.
"""

import json
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]  # the repository

DUMP = """import experiments.fattree.spec.guarded.k{k}.Model
open LeanBatfish.Model in
#eval do
  let n := FatTree.Guarded.K{k}.network
  let hosts := n.routers.toList.map fun (r : Router) => "\\"" ++ r.config.hostname ++ "\\""
  let senders := n.routers.toList.map fun (r : Router) =>
    "[" ++ ",".intercalate (r.bgpLinks.toList.map fun (l : BgpLink) => toString l.sender) ++ "]"
  IO.println ("{{\\"hosts\\": [" ++ ",".intercalate hosts ++ "], \\"senders\\": [" ++
    ",".intercalate senders ++ "]}}")
"""


def topology(k):
    cache = HERE / "cache" / f"k{k}.json"
    if cache.exists():
        return json.loads(cache.read_text())
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "Dump.lean"
        f.write_text(DUMP.format(k=k))
        out = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, check=True,
                             capture_output=True, text=True).stdout
    line = next(l for l in out.splitlines() if l.startswith("{"))
    t = json.loads(line)
    cache.parent.mkdir(exist_ok=True)
    cache.write_text(json.dumps(t))
    return t


if __name__ == "__main__":
    import sys
    t = topology(int(sys.argv[1]))
    print(len(t["hosts"]), "routers,", sum(len(s) for s in t["senders"]), "sessions")
