"""Write the Lean models and the challenges.

    python3 experiments/fattree/challenges.py

For each size with an export (`spec/exits/k<K>/export/`), writes `spec/exits/k<K>/Model.lean` and the
theorems to prove, left as `sorry`, in `spec/exits/Challenges/K<K>/`.
"""

from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = "experiments.fattree.spec"
NET = "exits"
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


# The number of failed links and withdrawn announcements together that the network survives.
FAILURES = {4: 1, 20: 3, 40: 7}


def challenges(k):
    f = FAILURES[k]
    head = lambda title, text: f'''import {LIB}.{NET}.k{k}.Model
import {LIB}.Properties.External

/-!
# {title} ({k} pods)

{text}
The requirement is in `{LIB}.Properties.External`.
-/

namespace FatTree.Exits.K{k}

open LeanBatfish LeanBatfish.Model

'''
    tail = f"\nend FatTree.Exits.K{k}\n"
    hyps = '''(p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)'''
    return {
        "ExternalRoute": head(
            "Every edge router reaches an external prefix",
            f'''The property to prove, for the fat tree with {k} pods: whichever prefix outside the fabric the WAN
announces at every core, for whichever one or two tenants, every edge router ends up with a
route to it.''') + f'''theorem external_route {hyps} :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S) := by
  sorry
''' + tail,
        "ExternalRouteDespiteFailures": head(
            "Every edge router reaches an external prefix despite failures",
            f'''The property to prove, for the fat tree with {k} pods: `ExternalRoute`, when links between routers
fail (`F`) and the WAN's announcement is missing, or comes and goes, at some cores (`W`), at most
{f} of them together.''') + f'''theorem external_route_despite_failures {hyps}
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ {f}) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) := by
  sorry
''' + tail,
    }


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
