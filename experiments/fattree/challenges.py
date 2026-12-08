"""Write the Lean models and the challenges of every fat tree.

    python3 experiments/fattree/challenges.py

For each policy and size with an export (`spec/<policy>/k<K>/export/`), writes
`spec/<policy>/k<K>/Model.lean` and the four theorems to prove, left as `sorry`, in
`spec/<policy>/Challenges/K<K>/`. `PROPERTIES` says which requirement
(`spec/Properties/<Name>.lean`) and which setting each policy's R, RF, V and VF use.
"""

from pathlib import Path

HERE = Path(__file__).resolve().parent
SPEC = HERE / "spec"
LIB = "experiments.fattree.spec"

POLICIES = ("plain", "guarded", "open", "irregular")
SIZES = (4, 12, 20, 40)

# The four challenges: key, file and theorem name, and whether links fail.
CHALLENGES = (
    ("R", "Reach", "reach", False),
    ("RF", "ReachDespiteFailures", "reach_despite_failures", True),
    ("V", "ValleyFree", "valley_free", False),
    ("VF", "ValleyFreeDespiteFailures", "valley_free_despite_failures", True),
)

# The requirement of each challenge, by policy, and a title for it.
REQUIREMENT = {
    "plain": {
        "R": ("Reach", "Every router reaches the destination"),
        "RF": ("ReachDespiteFailures",
               "Every edge router reaches the destination when links fail"),
        "V": ("EdgeValleyFree", "Edge routers reach the destination along valley-free paths"),
        "VF": ("EdgeValleyFreeDespiteFailures",
               "Edge routers keep valley-free paths to the destination when links fail"),
    },
    "guarded": {
        "R": ("Reach", "Every router reaches the destination"),
        "RF": ("ReachDespiteFailures",
               "Every edge router reaches the destination when links fail"),
        "V": ("ValleyFree", "Every router reaches the destination along a valley-free path"),
        "VF": ("ValleyFreeDespiteFailures",
               "Edge routers reach the destination along valley-free paths when links fail"),
    },
    "open": {
        "R": ("ReachOrigin",
              "Every router reaches the destination, whatever comes from outside"),
        "RF": ("ReachOriginDespiteFailures",
               "Every edge router reaches the destination when links fail, whatever comes "
               "from outside"),
        "V": ("ValleyFree",
              "Every router reaches the destination along a valley-free path, whatever comes "
              "from outside"),
        "VF": ("ValleyFreeDespiteFailures",
               "Edge routers reach the destination along valley-free paths when links fail, "
               "whatever comes from outside"),
    },
}
REQUIREMENT["irregular"] = REQUIREMENT["guarded"]

# What the routers receive from outside, by policy.
SETTING = {"plain": "Quiet", "guarded": "Quiet", "open": "Open", "irregular": "Quiet"}


def namespace(policy, k):
    return f"FatTree.{policy.capitalize()}.K{k}"


def model(policy, k):
    return f'''import LeanBatfish

/-!
# The fat tree with {k} pods, policy `{policy}`

The configurations in `configs/`, written by
`experiments/fattree/generate.py {k} --policy {policy}`, as Batfish models them (`export/`,
written by `tools/export.py`).

Defines `{namespace(policy, k)}.snapshot`, `{namespace(policy, k)}.network` and
`{namespace(policy, k)}.converged` (see `LeanBatfish.Model.Command`).
-/

{options(k)}batfish_snapshot {namespace(policy, k)} from "export"
'''


def options(k):
    if k < 20:
        return "set_option maxRecDepth 1000000 in\n"
    if k < 40:
        return "set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n"
    return """-- At this size the compiler's extraction of closed subterms from the snapshot had not finished
-- after 15 minutes (the whole build takes 5 without it); the snapshot is a closed term anyway.
set_option maxRecDepth 100000000 in
set_option maxHeartbeats 0 in
set_option compiler.extract_closed false in
"""


def challenge(policy, k, key, name, theorem, fails):
    req, title = REQUIREMENT[policy][key]
    setting = SETTING[policy]
    ns = namespace(policy, k)
    f = k // 2 - 1
    may_fail = f" With {k} pods, any {f} link{'s' if f != 1 else ''} may fail." if fails else ""
    head = f'''import {LIB}.{policy}.k{k}.Model
import {LIB}.Properties.{req}

/-!
# {key}. {title} ({k} pods, policy `{policy}`)

The property to prove, for the fat tree with {k} pods under the policy `{policy}`.{may_fail}
Its requirement is in `{LIB}.Properties.{req}`.
-/

namespace {ns}

open LeanBatfish LeanBatfish.Model

'''
    if fails:
        body = f'''theorem {theorem} (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ {f}) :
    network.system.EventuallyStableExcept (bothWays network F) ({setting} network) network.init
      ({req}.Requirement network) := by
  sorry
'''
    else:
        body = f'''theorem {theorem} :
    network.system.EventuallyStable ({setting} network) network.init
      ({req}.Requirement network) := by
  sorry
'''
    return head + body + f"\nend {ns}\n"


def main():
    for policy in POLICIES:
        for k in SIZES:
            net = SPEC / policy / f"k{k}"
            if not (net / "export").is_dir():
                continue
            (net / "Model.lean").write_text(model(policy, k))
            out = SPEC / policy / "Challenges" / f"K{k}"
            out.mkdir(parents=True, exist_ok=True)
            for key, name, theorem, fails in CHALLENGES:
                (out / f"{name}.lean").write_text(challenge(policy, k, key, name, theorem, fails))
            print(f"{policy}, k={k}: model and {len(CHALLENGES)} challenges")


if __name__ == "__main__":
    main()
