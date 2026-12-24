import experiments.fattree.runs.trial.Iface

/-!
# Facts about the network's structure, by computation

Topology and configuration literals only: indices, sessions, which tables and processes are
empty, the prefixes of the connected routes.
-/

namespace FatTree.Guarded.K4.VF
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

theorem size_eq : network.size = 20 := by native_decide

theorem index_eq : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide

/-- `edge0_0`. -/
def i12 : Fin network.size := ⟨12, by rw [size_eq]; decide⟩

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem senders_lt : ∀ i : Fin network.size, ∀ l ∈ network.routers[i].bgpLinks,
    l.sender < network.size ∧ l.sender ≠ i.val := by native_decide

theorem hostnames : ∀ i : Fin network.size, ∃ h : i.val < snapshot.configs.size,
    network.routers[i].config.hostname = snapshot.configs[i.val].hostname ∧
      uniqueHost snapshot snapshot.configs[i.val].hostname = true := by native_decide

theorem config_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i.val := by
  obtain ⟨h, hn, hu⟩ := hostnames i
  rw [configAt_eq, getElem!_pos snapshot.configs i.val h]
  exact config_eq_of_hostname snapshot (config_mem_of_ofSnapshot snapshot i) h hu hn

/-- The parts of a router that play no part here: no OSPF, IS-IS, statics, generated routes,
announcements, outside peers, aggregates; sessions without add-path or generated routes. -/
def plainB (r : Router) : Bool :=
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospfLocal.isEmpty &&
  r.isisLocal1.isEmpty && r.isisLocal2.isEmpty && r.announcements.isEmpty &&
  r.externalPeers.isEmpty && r.config.exportBgpFromBgpRib &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.bgpLinks.all fun l => !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty

theorem plain : ∀ i : Fin network.size, plainB network.routers[i] = true := by native_decide

/-- The connected route of the link of each session: a route of the base, of distance and
metric 0, for the /31 of the neighbor's address. -/
def connB (r : Router) : Bool :=
  r.bgpLinks.all fun l => r.base.any fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting &&
    !c.nonForwarding && c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩

theorem conn : ∀ i : Fin network.size, connB network.routers[i] = true := by native_decide

/-- Only `edge0_0` has base routes in the block: its connected route, without BGP attributes. -/
theorem base_block : ∀ i : Fin network.size, ∀ c ∈ network.routers[i].base, block c.network = true →
    i.val = 12 ∧ c.bgp = none ∧ c.generated = false ∧ c.protocol = .connected ∧ c.admin = 0 ∧
      c.metric = 0 ∧ c.nonRouting = false := by native_decide

theorem base_dst : ∃ c ∈ network.routers[i12].base,
    c.network = FatTree.dst ∧ c.bgp = none ∧ c.protocol = .connected := by native_decide

theorem bgp12 : ∃ p, network.routers[i12].bgp = some p ∧
    p.routerId = ⟨2886729734⟩ ∧ p.ebgpAdminCost = 20 ∧
    p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
    p.independentNetworkPolicy = none := by native_decide

end FatTree.Guarded.K4.VF
