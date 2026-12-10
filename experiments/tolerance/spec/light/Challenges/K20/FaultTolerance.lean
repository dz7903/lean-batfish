import experiments.tolerance.spec.light.k20.Model
import experiments.tolerance.spec.Properties.Reach

/-!
# The fault tolerance of the fat tree with 20 pods, assignment `light`

How many failed links does the network survive? Define `tolerance`, the number of failed links
the network tolerates for the requirement of `experiments.tolerance.spec.Properties.Reach` (every edge router selects
a BGP route for the destination), and prove that it is the largest: the network tolerates
`tolerance` failed links (`tolerates`), and it does not tolerate one more (`not_more`).

`tolerance` must be a number that Lean computes: `#eval Tolerance.Light.K20.tolerance` prints it.
-/

namespace Tolerance.Light.K20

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

end Tolerance.Light.K20
