import experiments.fattree.runs.trial.Defs

/-!
# Shortest routes win

At a router other than `edge0_0`, a route of its interface with a shortest path (`d` ASes) beats
every other route of its interface (`Dominates`, by the solver): they have the same weight,
local preference and protocol, and a longer path.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- A shortest route of role `ρ`. -/
def Short (ρ : Role) (r : Route) : Prop := ∃ a, r.bgp = some a ∧ a.asPath.length = ρ.d

set_option maxHeartbeats 4000000

theorem dom_a0 : Dominates (IfaceB .a0) (Short .a0) := by
  dominates_vc [IfaceB, Learned, Short, Role.d, Role.re]
theorem dom_e0 : Dominates (IfaceB .e0) (Short .e0) := by
  dominates_vc [IfaceB, Learned, Short, Role.d, Role.re]
theorem dom_c : Dominates (IfaceB .c) (Short .c) := by
  dominates_vc [IfaceB, Learned, Short, Role.d, Role.re]
theorem dom_a : Dominates (IfaceB .a) (Short .a) := by
  dominates_vc [IfaceB, Learned, Short, Role.d, Role.re]
theorem dom_e : Dominates (IfaceB .e) (Short .e) := by
  dominates_vc [IfaceB, Learned, Short, Role.d, Role.re]

theorem dom (ρ : Role) (hρ : ρ ≠ .e00) : Dominates (IfaceB ρ) (Short ρ) := by
  cases ρ
  · exact absurd rfl hρ
  · exact dom_a0
  · exact dom_e0
  · exact dom_c
  · exact dom_a
  · exact dom_e

end FatTree.Plain.K20.Sol
