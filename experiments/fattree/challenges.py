"""Write the Lean models and the challenges.

    python3 experiments/fattree/challenges.py

For each size with an export (`spec/policies/k<K>/export/`), writes `spec/policies/k<K>/Model.lean` and the
theorems to prove, left as `sorry`, in `spec/policies/Challenges/K<K>/`.
"""

from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = "experiments.fattree.spec"
NET = "policies"
SIZES = (4, 12)

OPTIONS = {
    4: "set_option maxRecDepth 1000000 in\n",
    12: "set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n",
    40: """-- At this size the compiler's extraction of closed subterms from the snapshot takes very long;
-- the snapshot is a closed term anyway.
set_option maxRecDepth 100000000 in
set_option maxHeartbeats 0 in
set_option compiler.extract_closed false in
""",
}


def model(k):
    ns = f"Company.{NET.capitalize()}.K{k}"
    return f'''import LeanBatfish

/-!
# The network with {k} regions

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
# Every branch router reaches an external prefix ({k} regions)

The property to prove, for the network with {k} regions: whichever prefix of a class of destinations the WAN
announces at every gateway, over whichever AS paths of one class and for whichever service, every branch
router ends up with a route to it.
The requirement is in `{LIB}.Properties.External`.
-/

namespace Company.Policies.K{k}

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    network.system.EventuallyStable (Announced network p t s) network.init
      (External.Requirement network p t s) := by
  sorry

end Company.Policies.K{k}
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
