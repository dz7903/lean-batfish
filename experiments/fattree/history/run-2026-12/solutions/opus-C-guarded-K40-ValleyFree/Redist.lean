import experiments.fattree.runs.trial.Iface

/-!
# `edge0_0`'s origination of the destination

The redistribution policy that `edge0_0`'s `network` statements compile to, run on a connected
route for the destination, gives `edge0_0`'s own BGP route (`Recv .e00`): a verification
condition on a symbolic route, unfolded on the literal configuration and sent to the solver.
-/

namespace FatTree.Guarded.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem redist_vc (p : BgpProcess) (hp : p.routerId = ⟨2886730148⟩) (x : Route)
    (hx : x.network = FatTree.dst) (hb : x.bgp = none) (hg : x.generated = false)
    (hpr : x.protocol = .connected) :
    Triple (Bgp.redistribute snapshot.configs[1200]! p
        (NameMap.find? snapshot.configs[1200]!.routingPolicies
          "~BGP_REDISTRIBUTION_POLICY:default~").get! .redistribute x) True
      (fun o => ∃ z, o = some z ∧ Recv .e00 z) (fun _ => False) := by
  route_cases x
  all_goals simp only [reduceCtorEq] at hb hx hg hpr ⊢
  all_goals subst_vars
  all_goals route_vc_prepare [Bgp.redistribute, Recv, IfB, NoNx, down]
  all_goals (try simp only [Bgp.fromMainRib, Option.isSome, Option.map] at *)
  all_goals (try simp at *)
  all_goals (try crush)
  all_goals (refine ⟨rfl, ?_, ?_, ?_⟩ <;> native_decide)

end FatTree.Guarded.K40.Sol
