import experiments.fattree.runs.trial.Defs

/-!
# Selection: a route along a shortest path beats any other route of the interface

One condition per role, proved by the solver (`dominates_vc`).
-/

namespace FatTree.PlainSol

open LeanBatfish LeanBatfish.Smt

theorem dom_aggr0 : Dominates (P .aggr0) (Conv .aggr0) := by
  dominates_vc [P, Conv, Learned, Role.d, Role.re]

theorem dom_edge0 : Dominates (P .edge0) (Conv .edge0) := by
  dominates_vc [P, Conv, Learned, Role.d, Role.re]

theorem dom_core : Dominates (P .core) (Conv .core) := by
  dominates_vc [P, Conv, Learned, Role.d, Role.re]

theorem dom_aggrP : Dominates (P .aggrP) (Conv .aggrP) := by
  dominates_vc [P, Conv, Learned, Role.d, Role.re]

theorem dom_edgeP : Dominates (P .edgeP) (Conv .edgeP) := by
  dominates_vc [P, Conv, Learned, Role.d, Role.re]

theorem dom (ρ : Role) (h : ρ ≠ .e00) : Dominates (P ρ) (Conv ρ) := by
  cases ρ with
  | e00 => exact absurd rfl h
  | aggr0 => exact dom_aggr0
  | edge0 => exact dom_edge0
  | core => exact dom_core
  | aggrP => exact dom_aggrP
  | edgeP => exact dom_edgeP

end FatTree.PlainSol
