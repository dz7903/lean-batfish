import experiments.fattree.runs.trial.Defs

/-!
# Facts about the topology and the configurations, by computation

None of these checks mentions a route that BGP carries: they are about the routers' sizes and
indices, their sessions, their processes and settings, and the routes their configurations
define (connected and local routes of interfaces, which are outside the block except for
`edge0_0`'s server subnet).
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The checks on one router. -/
def routerChk (r : Router) : Bool :=
  r.index < 20 &&
  r.announcements.all (outsideB block ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.bgpLinks.all (fun l => decide (l.sender < 20) && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network)) &&
  r.externalPeers.all (fun e => rejectsNet FatTree.dst r.config e.2) &&
  r.config.exportBgpFromBgpRib &&
  -- The base routes: outside the block, except `edge0_0`'s connected route, without BGP
  -- attributes; all routing, at distance and metric 0.
  r.base.all (fun y => (outsideB block y.network ||
      (r.index == 12 && y.bgp.isNone && !y.generated && y.metric == 0)) &&
    !y.nonRouting && y.admin == 0 && y.metric == 0) &&
  (r.index == 12 || r.base.all (outsideB block ·.network)) &&
  -- Each neighbor's address is in the subnet of a connected route.
  r.bgpLinks.all (fun l => r.base.any fun y =>
    !y.nonForwarding && y.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩)

theorem size_eq : network.size = 20 := by native_decide

theorem routers_chk : network.routers.all routerChk = true := by native_decide

theorem chk (i : Fin network.size) : routerChk network.routers[i] = true :=
  Array.all_eq_true'.mp routers_chk _ (Array.getElem_mem _)

theorem index_chk : (List.finRange network.size).all (fun i => network.routers[i].index == i.val)
    = true := by native_decide

theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := by
  have := List.all_eq_true.mp index_chk i (List.mem_finRange i)
  simpa using this

/-! ## The configurations are the snapshot's -/

theorem host_chk : (List.finRange network.size).all (fun i =>
    decide (i.val < snapshot.configs.size) &&
    uniqueHost snapshot (snapshot.configs[i.val]!.hostname) &&
    network.routers[i].config.hostname == snapshot.configs[i.val]!.hostname) = true := by
  native_decide

theorem config_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i.val := by
  have h := List.all_eq_true.mp host_chk i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hlt, hu⟩, hh⟩ := h
  rw [configAt_eq]
  rw [getElem!_pos snapshot.configs i.val hlt] at hu hh ⊢
  exact config_eq_of_hostname snapshot (config_mem_of_ofSnapshot snapshot i) hlt hu hh

/-! ## `edge0_0` -/

theorem r12_chk : (network.routers[12]!.bgp.map (fun p =>
      (p.redistributionPolicy, p.independentNetworkPolicy))) =
    some (some "~BGP_REDISTRIBUTION_POLICY:default~", none) ∧
    network.routers[12]!.base.any (fun y => y.network == FatTree.dst && y.bgp.isNone &&
      !y.generated && y.metric == 0 && y.protocol == .connected) = true := by
  constructor <;> native_decide

/-! ## The CB-edges -/

theorem cbEdges_chk : cbEdges.all (fun e => decide (e.1 < 20) && decide (e.2 < 20) &&
    e.2 != 12 && !(iface e.2).2.2 &&
    network.routers[e.2]!.bgpLinks.any (·.sender == e.1)) = true := by native_decide

end FatTree.Open.K4.Sol
