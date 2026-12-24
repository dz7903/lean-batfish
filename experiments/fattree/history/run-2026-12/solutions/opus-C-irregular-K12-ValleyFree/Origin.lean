import experiments.fattree.runs.trial.Links

/-!
# The origination of the destination at `edge0_0`

`edge0_0` originates its server subnet by a `network` statement: Batfish's redistribution
policy accepts the connected subnet into BGP. `origin_triple` says, with the SMT solver, that
it gives a route of `edge0_0`'s interface. The triple is about the snapshot's literal
configuration, which `config_e00` identifies with the network's (`config_eq_of_hostname`).
-/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

set_option maxRecDepth 100000

theorem e00_lt' : e00 < network.size := by native_decide

theorem e00_lt_snap : e00 < snapshot.configs.size := by native_decide

theorem unique_e00 : uniqueHost snapshot (snapshot.configs[e00]'e00_lt_snap).hostname = true := by
  native_decide

theorem host_e00 : (network.routers[e00]'e00_lt').config.hostname =
    (snapshot.configs[e00]'e00_lt_snap).hostname := by
  native_decide

theorem mem_e00 : (network.routers[e00]'e00_lt').config ∈ snapshot.configs :=
  config_mem_of_ofSnapshot snapshot (m := _) ⟨e00, e00_lt'⟩

/-- `edge0_0`'s configuration is the snapshot's literal one. -/
theorem config_e00' : (network.routers[e00]'e00_lt').config = snapshot.configs[e00]! := by
  rw [getElem!_pos snapshot.configs e00 e00_lt_snap]
  exact config_eq_of_hostname snapshot mem_e00 e00_lt_snap unique_e00 host_e00

theorem stepCheck_ok' : network.stepCheck = true := by native_decide

/-- The policy of `edge0_0`'s `network` statements. -/
def polE00 : RoutingPolicy :=
  ((snapshot.configs[e00]!).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get!

set_option crush.backend "cvc5" in
/-- **Origination at `edge0_0`** (solver): its connected subnet, redistributed by its
`network` statement, gives a route of its interface. -/
theorem origin_triple (p : BgpProcess) (x : Route) (h1 : x.network = FatTree.dst)
    (h2 : x.bgp = none) (h3 : x.generated = false) (h4 : x.protocol = .connected) :
    Triple (Bgp.redistribute (snapshot.configs[e00]!) p polE00 .redistribute x) True
      (fun o => ∃ z, o = some z ∧ IfaceK .originBgp [""] z) (fun _ => False) := by
  route_vc_prepare [h1, h2, h3, h4, Bgp.fromMainRib, Route.isBgpRoute, Route.nextHopIp?,
    Bgp.redistribute, polE00, e00, IfaceK, DOWN, Bgp.noAdvertise, Bgp.noExport, List.mem_cons,
    List.not_mem_nil, or_false]
  all_goals first | (simp at *; done) | crush

end FatTree.Irregular.K12.Trial
