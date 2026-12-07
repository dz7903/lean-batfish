import Lean

/-!
# The simp set of the policy unfolding

`policy_unfold` collects the equations that run the policy interpreter on a concrete policy:
the interpreter's equations for each statement and expression constructor (never for a
statement that is a variable), and the unrolling of loops over literal arrays.
-/

register_simp_attr policy_unfold
register_simp_attr transfer_simp
