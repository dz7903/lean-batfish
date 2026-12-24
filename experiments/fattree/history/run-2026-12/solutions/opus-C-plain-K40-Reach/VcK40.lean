import experiments.fattree.runs.trial.Tables
import experiments.fattree.spec.plain.k40.Model

/-!
# The verification conditions of the links of the fat tree with 40 pods, by the solver
-/

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- What every link carries stays within the receiver's interface. -/
def inv40 : LinkTable (Nat × Nat × Nat) := invTable FatTree.Plain.K40.network

/-- The links from a router one step closer to the origin deliver a shortest-path route. -/
def del40 : LinkTable (Nat × Nat × Nat) := delTable FatTree.Plain.K40.network

set_option crush.timeout 60 in
link_classes inv40_ok : inv40
  unfolding [invTable, PreInv, PostInv, Iface, Good, Learned, Orig, Conn, shape, dist, rfOf, hasOrigin_prepend, containsAs_of_hasOrigin]

set_option crush.timeout 60 in
link_classes del40_ok : del40 unfolding [delTable, Iface, Good, Learned, Orig, Conn, shape, dist, rfOf, hasOrigin_prepend, containsAs_of_hasOrigin]

/-! ## Selection: a shortest-path route beats any other route of the interface -/

theorem dom1 : Dominates (Learned 1) (Good 1) := by dominates_vc [Learned, Good, dist, shape]
theorem dom2 : Dominates (Learned 2) (Good 2) := by dominates_vc [Learned, Good, dist, shape]
theorem dom3 : Dominates (Learned 3) (Good 3) := by dominates_vc [Learned, Good, dist, shape]
theorem dom4 : Dominates (Learned 4) (Good 4) := by dominates_vc [Learned, Good, dist, shape]
theorem dom5 : Dominates (Learned 5) (Good 5) := by dominates_vc [Learned, Good, dist, shape]

/-! ## `edge0_0` originates the destination from its connected route -/

/-- `edge0_0`'s configuration, a literal of the snapshot. -/
abbrev cfg00 : Configuration := FatTree.Plain.K40.snapshot.configs[1200]!

set_option maxHeartbeats 4000000 in
/-- Redistributing `edge0_0`'s connected route gives the route it originates. -/
theorem redist_vc : ∀ (p : BgpProcess) (pol : RoutingPolicy),
    cfg00.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol →
    ∀ x, Conn x → x.network = dst →
    Triple (Bgp.redistribute cfg00 p pol .redistribute x) True
      (fun o => ∃ y, o = some y ∧ Orig y) (fun _ => False) := by
  intro p pol hpol x hx hn
  simp only [LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  rw [show dst = { addr := { bits := 167772160 }, len := 24 } by decide] at hn
  route_cases x
  all_goals simp only [Conn, Orig, reduceCtorEq, false_and, and_false] at hx ⊢
  all_goals split_ands_at_hyps
  all_goals subst_vars
  all_goals route_vc [Bgp.redistribute, Bgp.fromMainRib, Route.isBgpRoute, Option.isSome_none]

end FatTree.Plain.Trial
