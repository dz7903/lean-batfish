"""Write the Lean models and the challenges.

    python3 experiments/fattree/challenges.py

For each size with an export (`spec/paths/k<K>/export/`), writes `spec/paths/k<K>/Model.lean` and the
theorems to prove, left as `sorry`, in `spec/paths/Challenges/K<K>/`.
"""

from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = "experiments.fattree.spec"
NET = "paths"
SIZES = (4, 20)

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
    return {"ExternalRoute": f'''import {LIB}.{NET}.k{k}.Model
import {LIB}.Properties.External

/-!
# Every edge router reaches an external prefix ({k} pods)

The property to prove, for the fat tree with {k} pods: whichever prefix outside the fabric the WAN
announces at every core, over whichever AS paths of one class, every edge router ends up with a
route to it.
The requirement is in `{LIB}.Properties.External`.
-/

namespace FatTree.Paths.K{k}

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  sorry

end FatTree.Paths.K{k}
'''}


def main():
    for k in SIZES:
        net = HERE / "spec" / NET / f"k{k}"
        if not (net / "export").exists():
            continue
        (net / "Model.lean").write_text(model(k))
        out = HERE / "spec" / NET / "Challenges" / f"K{k}"
        out.mkdir(parents=True, exist_ok=True)
        for name, text in challenges(k).items():
            (out / f"{name}.lean").write_text(text)
        print(f"{NET}, k={k}: model and challenges")


if __name__ == "__main__":
    main()
