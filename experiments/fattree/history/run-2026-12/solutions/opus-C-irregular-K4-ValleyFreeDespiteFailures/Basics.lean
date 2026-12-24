import experiments.fattree.runs.trial.Interfaces

/-!
# Facts about the structure of the network, checked by computation

None of these mentions a route a BGP link carries: the size and the order of the routers, their
configurations, sessions and processes, and the configuration literals of their connected
routes.
-/

namespace FatTree.Irregular.K4.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The block of prefixes the invariant is about: the destination. -/
def blk : Prefix → Bool := fun p => decide (p = FatTree.dst)

theorem size_eq : network.size = 20 := by native_decide

theorem index_eq : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

/-- The hostnames tell the configurations apart, and the routers have the snapshot's
configurations in order. -/
theorem hostnames : ∀ i : Fin network.size, ∃ h : i.val < snapshot.configs.size,
    uniqueHost snapshot snapshot.configs[i.val].hostname = true ∧
    network.routers[i].config.hostname = snapshot.configs[i.val].hostname := by
  native_decide

theorem cfg_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i.val := by
  obtain ⟨h, hu, hn⟩ := hostnames i
  have hc : network.routers[i].config ∈ snapshot.configs := config_mem_of_ofSnapshot snapshot i
  rw [config_eq_of_hostname snapshot hc h hu hn, configAt_eq, getElem!_pos snapshot.configs i.val h]

/-! What the update of each router uses besides BGP sessions: nothing in the block. -/

theorem statics_ok : ∀ i : Fin network.size,
    network.routers[i].conditionalStatics.all (outsideB blk ·.network) = true := by native_decide
theorem generated_ok : ∀ i : Fin network.size,
    network.routers[i].vrf.generatedRoutes.all (outsideB blk ·.network) = true := by native_decide
theorem ospfLocal_ok : ∀ i : Fin network.size,
    network.routers[i].ospfLocal.all (outsideB blk ·.network) = true := by native_decide
theorem isisLocal1_ok : ∀ i : Fin network.size,
    network.routers[i].isisLocal1.all (outsideB blk ·.network) = true := by native_decide
theorem isisLocal2_ok : ∀ i : Fin network.size,
    network.routers[i].isisLocal2.all (outsideB blk ·.network) = true := by native_decide
theorem ospf_none : ∀ i : Fin network.size, network.routers[i].ospf = none := by native_decide
theorem isis_none : ∀ i : Fin network.size, network.routers[i].isis = none := by native_decide
theorem ospfLinks_nil : ∀ i : Fin network.size, network.routers[i].ospfLinks = #[] := by
  native_decide
theorem isisLinks_nil : ∀ i : Fin network.size, network.routers[i].isisLinks = #[] := by
  native_decide
theorem announcements_ok : ∀ i : Fin network.size,
    network.routers[i].announcements.all (outsideB blk ·.network) = true := by native_decide
theorem externalPeers_nil : ∀ i : Fin network.size, network.routers[i].externalPeers = #[] := by
  native_decide
theorem exportBgpFromBgpRib_ok : ∀ i : Fin network.size,
    network.routers[i].config.exportBgpFromBgpRib = true := by native_decide

/-- The BGP process of each router. -/
def bgpB (p : BgpProcess) : Bool :=
  p.aggregates.all (outsideB blk ·.network) && !(Bgp.ribSettings p).multipath &&
    p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
    p.independentNetworkPolicy.isNone

theorem bgp_ok : ∀ i : Fin network.size, ∃ p, network.routers[i].bgp = some p ∧ bgpB p = true := by
  native_decide

theorem bgp_some (i : Fin network.size) : ∃ p, network.routers[i].bgp = some p ∧
    p.aggregates.all (outsideB blk ·.network) = true ∧ (Bgp.ribSettings p).multipath = false ∧
    p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
    p.independentNetworkPolicy = none := by
  obtain ⟨p, hp, hb⟩ := bgp_ok i
  simp only [bgpB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at hb
  exact ⟨p, hp, hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩

/-- The sessions of each router: no add-path, no routes generated for a neighbor in the block,
neighbors in the network and other than the router. -/
def linkB (i : Nat) (l : BgpLink) : Bool :=
  !l.session.reverse.additionalPaths && !l.session.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
    decide (l.sender < network.size) && l.sender != i

theorem links_ok : ∀ i : Fin network.size, network.routers[i].bgpLinks.all (linkB i.val) = true := by
  native_decide

theorem link_facts {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    l.session.reverse.additionalPaths = false ∧ l.session.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) = true ∧
    l.sender < network.size ∧ l.sender ≠ i.val := by
  have h := Array.all_eq_true'.mp (links_ok i) l hl
  simp only [linkB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The connected routes: outside the block except at `edge0_0`, whose connected route to the
destination has no BGP attributes; and each router has a connected route to the subnet of each
of its BGP neighbors. -/
def baseB (i : Nat) (r : Router) : Bool :=
  r.base.all (fun y => outsideB blk y.network ||
    (i == 12 && y.bgp.isNone && decide (y.protocol = .connected) && !y.generated)) &&
  r.bgpLinks.all fun l => r.base.any fun c =>
    c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding &&
    decide (c.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩)

theorem base_ok : ∀ i : Fin network.size, baseB i.val network.routers[i] = true := by native_decide

/-- `edge0_0` has a connected route to the destination. -/
theorem base12 : ∃ h : 12 < network.size, network.routers[12].base.any (fun c =>
    c.admin == 0 && c.metric == 0 && !c.nonRouting && c.bgp.isNone &&
    decide (c.protocol = .connected) && !c.generated && decide (c.network = FatTree.dst)) = true := by
  native_decide

end FatTree.Irregular.K4.VF
