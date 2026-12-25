"""Write the Lean models and the challenges.

    python3 experiments/fattree/challenges.py

For each size with an export (`spec/tenants/k<K>/export/`), writes `spec/tenants/k<K>/Model.lean` and the
theorems to prove, left as `sorry`, in `spec/tenants/Challenges/K<K>/`.
"""

from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = "experiments.fattree.spec"
NET = "tenants"
SIZES = (4, 20, 40)

OPTIONS = {
    4: "set_option maxRecDepth 1000000 in\n",
    20: "set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n",
    40: """-- At this size the compiler's extraction of closed subterms from the snapshot takes very long;
-- the snapshot is a closed term anyway.
set_option maxRecDepth 100000000 in
set_option maxHeartbeats 0 in
set_option compiler.extract_closed false in
""",
}


def model(k):
    ns = f"FatTree.{NET.capitalize()}.K{k}"
    return f'''import LeanBatfish

/-!
# The fat tree with {k} pods

The configurations in `configs/`, as Batfish models them (`export/`).

Defines `{ns}.snapshot`, `{ns}.network` and `{ns}.converged` (see
`LeanBatfish.Model.Command`).
-/

{OPTIONS[k]}batfish_snapshot {ns} from "export"
'''


def challenges(k):
    h = k // 2
    return {"AllDestinations": f'''import {LIB}.{NET}.k{k}.Model
import {LIB}.Properties.Reach

/-!
# Every edge router reaches every server subnet ({k} pods)

The property to prove, for the fat tree with {k} pods: whichever edge router `edge<p>_<x>` the
destination belongs to ({k * h} of them), every edge router ends up with a route to it. The
requirement is in `{LIB}.Properties.Reach`.
-/

namespace FatTree.Tenants.K{k}

open LeanBatfish LeanBatfish.Model

theorem all_destinations (p x : Nat) (hp : p < {k}) (hx : x < {h}) :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network (serverSubnet p x)) := by
  sorry

end FatTree.Tenants.K{k}
'''}


def main():
    for k in SIZES:
        net = HERE / "spec" / NET / f"k{k}"
        (net / "Model.lean").write_text(model(k))
        out = HERE / "spec" / NET / "Challenges" / f"K{k}"
        out.mkdir(parents=True, exist_ok=True)
        for name, text in challenges(k).items():
            (out / f"{name}.lean").write_text(text)
        print(f"{NET}, k={k}: model and challenges")


if __name__ == "__main__":
    main()
