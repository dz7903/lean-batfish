import experiments.fattree.runs.trial.Defs

/-!
# Facts about the topology and the configurations, by computation

None of these mentions a route the routers exchange: they are about the routers' configured
routes, processes, sessions and addresses.
-/

namespace FatTree.Plain.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

theorem size_eq : network.size = 20 := by native_decide

theorem index_eq : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide

theorem hosts : ∀ i : Fin network.size, i.val < snapshot.configs.size ∧
    network.routers[i].config.hostname = (snapshot.configs[i.val]!).hostname ∧
    uniqueHost snapshot (snapshot.configs[i.val]!).hostname = true := by native_decide

theorem config_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i.val := by
  obtain ⟨hj, hn, hu⟩ := hosts i
  rw [configAt_eq, getElem!_pos snapshot.configs i.val hj] at *
  exact config_eq_of_hostname snapshot (config_mem_of_ofSnapshot snapshot i) hj hu hn

theorem step_check : network.stepCheck = true := by native_decide

theorem fwd_check : ∀ i : Fin network.size, fwdRouterB network.routers[i] = true := by
  native_decide

theorem quiet_parts : ∀ i : Fin network.size,
    network.routers[i].conditionalStatics = #[] ∧ network.routers[i].vrf.generatedRoutes = #[] ∧
    network.routers[i].ospf = none ∧ network.routers[i].isis = none ∧
    network.routers[i].ospfLinks.size = 0 ∧ network.routers[i].isisLinks.size = 0 ∧
    network.routers[i].ospfLocal = #[] ∧ network.routers[i].isisLocal1 = #[] ∧
    network.routers[i].isisLocal2 = #[] ∧ network.routers[i].announcements.size = 0 ∧
    network.routers[i].externalPeers.size = 0 ∧
    network.routers[i].config.exportBgpFromBgpRib = true := by native_decide

theorem bgp_parts : ∀ i : Fin network.size,
    (network.routers[i].bgp.map fun p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath)
      = some true := by native_decide

theorem link_parts : ∀ i : Fin network.size, ∀ l ∈ network.routers[i].bgpLinks.toList,
    l.sender < 20 ∧ l.sender ≠ i.val ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes.size = 0 ∧
    (l.sender = 12 → role i.val = 1) := by native_decide

theorem link_ips : ∀ i : Fin network.size, ∀ l ∈ network.routers[i].bgpLinks.toList,
    ∀ l' ∈ network.routers[i].bgpLinks.toList, l.session.remoteIp = l'.session.remoteIp →
    l.sender = l'.sender := by native_decide

theorem link_resolve : ∀ i : Fin network.size, ∀ l ∈ network.routers[i].bgpLinks.toList,
    ∃ b ∈ network.routers[i].base.toList,
      b.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧ b.nonRouting = false := by
  native_decide

theorem base_parts : ∀ i : Fin network.size, ∀ b ∈ network.routers[i].base.toList,
    b.network ≠ dst ∨ (i.val = 12 ∧ b.bgp = none ∧ b.generated = false ∧
      b.protocol = .connected ∧ b.admin = 0 ∧ b.metric = 0 ∧ b.nonRouting = false) := by
  native_decide

theorem base12 : ∀ i : Fin network.size, i.val = 12 →
    ∃ b ∈ network.routers[i].base.toList, b.network = dst := by native_decide

theorem orig12_parts : ∀ i : Fin network.size, i.val = 12 →
    (network.routers[i].bgp.map fun p => bgpOrigination network.routers[i].config p) =
      some [(some "~BGP_REDISTRIBUTION_POLICY:default~", .redistribute), (none, .network)] := by
  native_decide

theorem pol12_some :
    ((configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").isSome
      = true := by native_decide

theorem edges' : ∀ i : Fin network.size, FatTree.tier (FatTree.hostOf network i) = some 0 →
    12 ≤ i.val := by native_decide

theorem edges (i : Fin network.size) (h : FatTree.IsEdge network i) : 12 ≤ i.val := edges' i h

end FatTree.Plain.K4.Trial
