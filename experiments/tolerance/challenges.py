"""Write the Lean models and the challenges of every network of the experiment.

    python3 experiments/tolerance/challenges.py

For each assignment and size with an export (`spec/<assignment>/k<K>/export/`), writes
`spec/<assignment>/k<K>/Model.lean` and the challenge
`spec/<assignment>/Challenges/K<K>/FaultTolerance.lean`: a number to define, `tolerance`, and
two theorems to prove about it, all left as `sorry`.
"""

from pathlib import Path

HERE = Path(__file__).resolve().parent
SPEC = HERE / "spec"
LIB = "experiments.tolerance.spec"

ASSIGNMENTS = ("light", "heavy")
SIZES = (4, 12, 20)


def namespace(assignment, k):
    return f"Tolerance.{assignment.capitalize()}.K{k}"


def options(k):
    if k < 12:
        return "set_option maxRecDepth 1000000 in\n"
    return """-- The compiler's extraction of closed subterms from a snapshot of this size takes minutes at
-- 12 pods and does not finish in 20 minutes at 20 pods (the whole build takes under a minute
-- without it); the snapshot is a closed term anyway.
set_option maxRecDepth 100000000 in
set_option maxHeartbeats 0 in
set_option compiler.extract_closed false in
"""


def model(assignment, k):
    ns = namespace(assignment, k)
    return f'''import LeanBatfish

/-!
# The fat tree with {k} pods, assignment `{assignment}`

The configurations in `configs/`, written by
`experiments/tolerance/generate.py {k} --assignment {assignment}`, as Batfish models them
(`export/`, written by `tools/export.py`).

Defines `{ns}.snapshot`, `{ns}.network` and `{ns}.converged` (see
`LeanBatfish.Model.Command`).
-/

{options(k)}batfish_snapshot {ns} from "export"
'''


def challenge(assignment, k):
    ns = namespace(assignment, k)
    return f'''import {LIB}.{assignment}.k{k}.Model
import {LIB}.Properties.Reach

/-!
# The fault tolerance of the fat tree with {k} pods, assignment `{assignment}`

How many failed links does the network survive? Define `tolerance`, the number of failed links
the network tolerates for the requirement of `{LIB}.Properties.Reach` (every edge router selects
a BGP route for the destination), and prove that it is the largest: the network tolerates
`tolerance` failed links (`tolerates`), and it does not tolerate one more (`not_more`).

`tolerance` must be a number that Lean computes: `#eval {ns}.tolerance` prints it.
-/

namespace {ns}

open LeanBatfish LeanBatfish.Model

/-- The fault tolerance of the network: the largest number of failed links it tolerates. -/
def tolerance : Nat := sorry

/-- Whichever links fail, as long as they are at most `tolerance`, every edge router ends up
with a route to the destination. -/
theorem tolerates : Tolerates network (Reach.Requirement network) tolerance := by
  sorry

/-- Some `tolerance + 1` links cannot all fail: with them down, some edge router does not end
up with a route to the destination. -/
theorem not_more : ¬ Tolerates network (Reach.Requirement network) (tolerance + 1) := by
  sorry

end {ns}
'''


def main():
    for assignment in ASSIGNMENTS:
        for k in SIZES:
            net = SPEC / assignment / f"k{k}"
            if not (net / "export").is_dir():
                continue
            (net / "Model.lean").write_text(model(assignment, k))
            out = SPEC / assignment / "Challenges" / f"K{k}"
            out.mkdir(parents=True, exist_ok=True)
            (out / "FaultTolerance.lean").write_text(challenge(assignment, k))
            print(f"{assignment}, k={k}: model and challenge")


if __name__ == "__main__":
    main()
