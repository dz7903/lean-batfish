import experiments.fattree.runs.trial.Defs

/-!
# Structural facts about the network, by computation (no route is mentioned)
-/

namespace FatTree.Exits.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

theorem size_eq : network.size = 20 := by native_decide

theorem index_eq : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide

theorem host_eq : ∀ i : Fin network.size, ∃ h : i.val < snapshot.configs.size,
    network.routers[i].config.hostname = snapshot.configs[i.val].hostname ∧
    uniqueHost snapshot snapshot.configs[i.val].hostname = true := by native_decide

theorem config_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i := by
  obtain ⟨h, hn, hu⟩ := host_eq i
  rw [configAt_eq, getElem!_pos snapshot.configs i.val h]
  exact config_eq_of_hostname snapshot (config_mem_of_ofSnapshot snapshot i) h hu hn

/-- What does not depend on routes, for every router. -/
def routerShape (r : Router) : Bool :=
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospfLocal.isEmpty &&
  r.isisLocal1.isEmpty && r.isisLocal2.isEmpty && r.ospf.isNone && r.isis.isNone &&
  r.ospfExport.isNone && r.isisExport.isNone &&
  r.ospfLinks.isEmpty && r.isisLinks.isEmpty && r.announcements.isEmpty &&
  r.addPathSessions.isEmpty &&
  (match r.bgp with
   | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
   | none => false) &&
  r.bgpLinks.all (fun l => decide (l.sender < 20) && l.sender != r.index &&
    !l.session.reverse.additionalPaths && l.session.reverse.localEnd.peer.generatedRoutes.isEmpty) &&
  r.base.all (fun y => fabricBlocks.any (·.containsPrefix y.network))

theorem shape : ∀ i : Fin network.size, routerShape network.routers[i] = true := by native_decide

theorem fwd : ∀ i : Fin network.size, fwdRouterB network.routers[i] = true := by native_decide



/-- What the exports over a link need. -/
def linkShape (r : Router) : Bool :=
  r.bgpLinks.all fun l => match network.routers[l.sender]? with
    | some k => (k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy).isSome &&
        k.config.exportBgpFromBgpRib && k.bgp.isSome
    | none => false

theorem links_shape : ∀ i : Fin network.size, linkShape network.routers[i] = true := by native_decide

theorem bgp_some : ∀ i : Fin network.size, network.routers[i].bgp.isSome = true := by native_decide

/-- The WAN peer of core `c`, at address `rip`; the core's address `lip` and AS `asn`. -/
def wanShape (r : Router) (asn : Nat) (lip rip : Ip) : Bool :=
  r.externalPeers.size == 1 && r.externalPeers.all fun (ip, s) =>
    ip == rip && s.localAs == asn && s.isEbgp && s.localEnd.af.importPolicy == some "FROM-WAN" &&
    !s.localEnd.af.routeReflectorClient && s.localEnd.process.ebgpAdminCost == 20 &&
    s.remoteIp == rip && s.remoteAs == 64500 && s.localIp == lip

theorem wan8 : wanShape network.routers[8]! 4200100000 ⟨3323068416⟩ ⟨3323068417⟩ = true := by
  native_decide
theorem wan9 : wanShape network.routers[9]! 4200100001 ⟨3323068418⟩ ⟨3323068419⟩ = true := by
  native_decide
theorem wan10 : wanShape network.routers[10]! 4200100002 ⟨3323068420⟩ ⟨3323068421⟩ = true := by
  native_decide
theorem wan11 : wanShape network.routers[11]! 4200100003 ⟨3323068422⟩ ⟨3323068423⟩ = true := by
  native_decide

theorem no_wan : ∀ i : Fin network.size, i.val ≠ 8 → i.val ≠ 9 → i.val ≠ 10 → i.val ≠ 11 →
    network.routers[i].externalPeers.isEmpty = true := by native_decide

/-- Each address router `r` hears a neighbor from is in a connected route of `r`. -/
def connShape (r : Router) : Bool :=
  (r.bgpLinks.all fun l => r.base.any fun y =>
    !y.nonRouting && y.network == Prefix.make l.session.remoteIp y.network.len) &&
  (r.externalPeers.all fun e => r.base.any fun y =>
    !y.nonRouting && y.network == Prefix.make e.1 y.network.len)

theorem conn_shape : ∀ i : Fin network.size, connShape network.routers[i] = true := by native_decide

theorem cores_are_cores : ∀ i : Fin network.size, 8 ≤ i.val → i.val ≤ 11 →
    tier (hostOf network i) = some 2 := by native_decide

theorem edges_are_edges : ∀ i : Fin network.size, tier (hostOf network i) = some 0 →
    tierOf i.val = 0 := by native_decide

end FatTree.Exits.K4.Sol
