import experiments.fattree.runs.trial.Defs

/-!
# Shortest routes win, and what the regexes of shortest paths exclude
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

set_option crush.timeout 60

/-- A route of kind `k` of the shortest length. -/
def Short (k : Kind) (r : Route) : Prop := ∃ a, r.bgp = some a ∧ a.asPath.length = k.d

theorem dom_a0 : Dominates (Pk .a0) (Short .a0) := by dominates_vc [Pk, PIn, Short, Kind.d]
theorem dom_e0x : Dominates (Pk .e0x) (Short .e0x) := by dominates_vc [Pk, PIn, Short, Kind.d]
theorem dom_c : Dominates (Pk .c) (Short .c) := by dominates_vc [Pk, PIn, Short, Kind.d]
theorem dom_ap : Dominates (Pk .ap) (Short .ap) := by dominates_vc [Pk, PIn, Short, Kind.d]
theorem dom_ep : Dominates (Pk .ep) (Short .ep) := by dominates_vc [Pk, PIn, Short, Kind.d]

theorem c_excl (p : AsPath) (h : Regex.find reC p.render = true) : Regex.find tokAggrP p.render = false := by
  unfold reC tokAggrP at *
  regular

theorem ap_excl (p : AsPath) (h : Regex.find reAp p.render = true) : Regex.find tokEdgeP p.render = false := by
  unfold reAp tokEdgeP at *
  regular

end FatTree.Plain.K12.Sol
