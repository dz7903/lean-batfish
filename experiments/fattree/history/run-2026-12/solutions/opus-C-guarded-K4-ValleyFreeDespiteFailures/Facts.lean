import experiments.fattree.runs.trial.Interfaces

/-!
# Facts about the network, by computation

The topology and configuration literals of the fat tree: they mention no route of the dynamics,
only the routers, their links and sessions, and what their configurations hold.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The block of the destination. -/
def block (p : Prefix) : Bool := p == FatTree.dst

theorem size_eq : network.size = 20 := by native_decide

theorem index_eq : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide

theorem cfg_facts : ∀ i : Fin network.size, i.val < snapshot.configs.size ∧
    uniqueHost snapshot (snapshot.configs[i.val]!).hostname = true ∧
    network.routers[i].config.hostname = (snapshot.configs[i.val]!).hostname := by native_decide

/-- Every router has the configuration of the snapshot at its index. -/
theorem cfg_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i.val := by
  obtain ⟨hlt, hu, hh⟩ := cfg_facts i
  have hmem : network.routers[i].config ∈ snapshot.configs := config_mem_of_ofSnapshot snapshot i
  rw [configAt_eq, getElem!_pos snapshot.configs i.val hlt] at *
  exact config_eq_of_hostname snapshot hmem hlt hu hh

theorem stepCheck_ok : network.stepCheck = true := by native_decide

/-- What every router's configuration is made of. -/
def routerB (r : Router) : Bool :=
  r.bgp.isSome && (r.bgp.map fun p => (Bgp.ribSettings p).multipath) == some false &&
  r.config.exportBgpFromBgpRib && r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty &&
  r.isisLinks.isEmpty && r.externalPeers.isEmpty && r.announcements.isEmpty &&
  (r.bgp.map fun p => p.aggregates.all (outsideB block ·.network)) == some true &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) && r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) && fwdRouterB r

theorem router_facts : ∀ i : Fin network.size, routerB network.routers[i] = true := by native_decide

/-- What every BGP link is made of: its sender is another router of the network, it does not
send additional paths nor generate routes in the block, and its receiver has a connected route
for the sender's address. -/
def linkB (i : Nat) (l : BgpLink) : Bool :=
  decide (l.sender < network.size) && decide (l.sender ≠ i) &&
  !l.session.reverse.additionalPaths &&
  l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
  network.routers[i]!.base.any fun y =>
    y.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ && !y.nonRouting

theorem link_facts : ∀ i : Fin network.size, ∀ l ∈ network.routers[i].bgpLinks, linkB i l = true := by
  native_decide

/-- The base routes of the routers other than `edge0_0` are outside the block. -/
theorem base_outside : ∀ i : Fin network.size, i.val ≠ 12 →
    network.routers[i].base.all (outsideB block ·.network) = true := by native_decide

/-- The base routes of `edge0_0` in the block are connected routes, and it has one. -/
theorem base12 : ∀ i : Fin network.size, i.val = 12 →
    (network.routers[i].base.all fun y => outsideB block y.network ||
      (y.bgp.isNone && !y.generated && y.protocol == .connected)) = true ∧
    (network.routers[i].base.any fun y => y.network == FatTree.dst && !y.nonRouting) = true := by
  native_decide

/-- The BGP process of `edge0_0`: its router id, distance and origination policies. -/
theorem bgp12 : ∀ i : Fin network.size, i.val = 12 →
    (network.routers[i].bgp.map fun p => (p.routerId, p.ebgpAdminCost, p.redistributionPolicy,
      p.independentNetworkPolicy)) =
      some (⟨2886729734⟩, 20, some "~BGP_REDISTRIBUTION_POLICY:default~", none) := by
  native_decide

/-- The edge routers (tier 0) are routers 12 to 19. -/
theorem edge_index : ∀ i : Fin network.size, FatTree.tier (FatTree.hostOf network i) = some 0 → 12 ≤ i.val := by
  native_decide

/-- The CB-edges' links are links of the network. -/
theorem cbLinks_ok : ∀ e ∈ cbLinks, (linkOf e.1 e.2).isSome ∧ e.1 < 20 ∧ e.2 < 20 ∧ e.2 ≠ 12 := by
  native_decide

theorem f_bgp : ∀ i : Fin network.size, network.routers[i].bgp.isSome = true := by native_decide
theorem f_multipath : ∀ i : Fin network.size,
    (network.routers[i].bgp.map fun p => (Bgp.ribSettings p).multipath) = some false := by
  native_decide
theorem f_export : ∀ i : Fin network.size, network.routers[i].config.exportBgpFromBgpRib = true := by
  native_decide
theorem f_ospf : ∀ i : Fin network.size, network.routers[i].ospf.isNone = true := by native_decide
theorem f_isis : ∀ i : Fin network.size, network.routers[i].isis.isNone = true := by native_decide
theorem f_ospfLinks : ∀ i : Fin network.size, network.routers[i].ospfLinks.size = 0 := by native_decide
theorem f_isisLinks : ∀ i : Fin network.size, network.routers[i].isisLinks.size = 0 := by native_decide
theorem f_ext : ∀ i : Fin network.size, network.routers[i].externalPeers.size = 0 := by native_decide
theorem f_ann : ∀ i : Fin network.size, network.routers[i].announcements.size = 0 := by native_decide
theorem f_aggr : ∀ i : Fin network.size,
    (network.routers[i].bgp.map fun p => p.aggregates.all (outsideB block ·.network)) = some true := by
  native_decide
theorem f_statics : ∀ i : Fin network.size,
    network.routers[i].conditionalStatics.all (outsideB block ·.network) = true := by native_decide
theorem f_gen : ∀ i : Fin network.size,
    network.routers[i].vrf.generatedRoutes.all (outsideB block ·.network) = true := by native_decide
theorem f_ospfLocal : ∀ i : Fin network.size,
    network.routers[i].ospfLocal.all (outsideB block ·.network) = true := by native_decide
theorem f_isisLocal1 : ∀ i : Fin network.size,
    network.routers[i].isisLocal1.all (outsideB block ·.network) = true := by native_decide
theorem f_isisLocal2 : ∀ i : Fin network.size,
    network.routers[i].isisLocal2.all (outsideB block ·.network) = true := by native_decide
theorem f_fwd : ∀ i : Fin network.size, fwdRouterB network.routers[i] = true := by native_decide

end FatTree.Guarded.K4.Proof
