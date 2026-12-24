import experiments.fattree.runs.trial.Defs

/-!
# What `edge0_0` originates

`edge0_0` originates its server subnet by redistributing its connected route into BGP, with the
policy Batfish makes of its `network` statements. These triples, about its configuration as
the snapshot has it, are proved by the solver (`route_vc`).
-/

namespace FatTree.Irregular.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged Std.WP

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The name of the policy of `edge0_0`'s `network` statements. -/
def origPolicyName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

/-- What redistribution at `edge0_0` gives of a route of its interface, in the block. -/
theorem orig_keep (p : BgpProcess) (x : Route) (hx : Iface 0 x) (hn : x.network = dst) :
    Triple (Bgp.redistribute snapshot.configs[300]! p
      (snapshot.configs[300]!.routingPolicies.find? origPolicyName).get! .redistribute x) True
      (fun o => ∀ z, o = some z → Orig z) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  all_goals simp only [Iface, Orig, down, Bgp.noAdvertise, Bgp.noExport, origPolicyName, Option.some.injEq, exists_eq_left',
    reduceCtorEq, false_and, and_false, exists_false, or_false, false_or] at hx hn ⊢
  all_goals route_vc [Bgp.redistribute, Bgp.fromMainRib]

/-- Redistribution at `edge0_0` gives a route of its connected route for the destination. -/
theorem orig_deliver (p : BgpProcess) (x : Route) (hx : x.generated = false ∧ x.bgp = none ∧
    x.protocol = .connected) (hn : x.network = dst) :
    Triple (Bgp.redistribute snapshot.configs[300]! p
      (snapshot.configs[300]!.routingPolicies.find? origPolicyName).get! .redistribute x) True
      (fun o => o.isSome = true) (fun _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  all_goals simp only [reduceCtorEq, false_and, and_false] at hx hn ⊢
  all_goals route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib]
  all_goals simp_all

end FatTree.Irregular.K20.Trial
