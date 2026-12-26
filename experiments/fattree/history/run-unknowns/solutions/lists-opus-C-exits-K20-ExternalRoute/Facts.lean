import experiments.fattree.runs.trial.Wan

/-!
# Facts about the network's structure, by computation

None of these mentions a route for the external prefix: they are about the topology, the
configurations, the sessions, and the routes the routers are configured with (connected and
local routes).
-/

namespace FatTree.Exits.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxRecDepth 100000

attribute [local irreducible] network snapshot

/-- Router `i` is the `i`-th router, with the `i`-th configuration of the snapshot. -/
def indexB (i : Fin network.size) : Bool :=
  network.routers[i].index == i.val && decide (i.val < snapshot.configs.size) &&
    uniqueHost snapshot snapshot.configs[i.val]!.hostname &&
    network.routers[i].config.hostname == snapshot.configs[i.val]!.hostname

theorem indexB_all : ∀ i : Fin network.size, indexB i = true := by native_decide

/-- What router `i` does not have, and what its BGP process and sessions are like. -/
def shapeB (i : Fin network.size) : Bool :=
  let r := network.routers[i]
  r.announcements.isEmpty && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospfLocal.isEmpty && r.isisLocal1.isEmpty && r.isisLocal2.isEmpty && r.ospf.isNone &&
  r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty && fwdRouterB r &&
  (match r.bgp with
    | some pr => pr.aggregates.isEmpty && !(Bgp.ribSettings pr).multipath
    | none => false) &&
  r.bgpLinks.all fun l => decide (l.sender < network.size) && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty

theorem shapeB_all : ∀ i : Fin network.size, shapeB i = true := by native_decide

/-- The configured routes of router `i` are for the fabric's blocks, and resolve the addresses
of its BGP peers. -/
def baseB (i : Fin network.size) : Bool :=
  let r := network.routers[i]
  r.base.all (fun y => fabricBlocks.any (·.containsPrefix y.network)) &&
  (r.bgpLinks.toList.map (·.session.remoteIp) ++ r.externalPeers.toList.map (·.1)).all fun ip =>
    r.base.any fun c => !c.nonRouting && c.network.containsIp ip

theorem baseB_all : ∀ i : Fin network.size, baseB i = true := by native_decide

/-- The peers outside the network: one per core, the WAN, whose import has one of the three
residual programs, over a session whose local AS is of the fabric; none elsewhere. -/
def wanB (i : Fin network.size) : Bool :=
  let r := network.routers[i]
  if tierOf i = 2 then
    r.externalPeers.size == 1 && decide (4200000000 ≤ (wanSess i).localAs) &&
    ((wanRes i).impPolicy == some wanTree0 || (wanRes i).impPolicy == some wanTree1 ||
      (wanRes i).impPolicy == some wanTree2)
  else r.externalPeers.isEmpty

theorem wanB_all : ∀ i : Fin network.size, wanB i = true := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

/-! ## Consequences -/

theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := by
  have := indexB_all i
  simp only [indexB, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1

theorem config_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i := by
  have h := indexB_all i
  simp only [indexB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hlt⟩, hu⟩, hname⟩ := h
  rw [getElem!_pos snapshot.configs i.val hlt] at hu hname
  rw [configAt_eq, getElem!_pos snapshot.configs i.val hlt]
  have key : ∀ N, N = Network.ofSnapshot snapshot → ∀ j : Fin N.size,
      N.routers[j].config ∈ snapshot.configs :=
    fun N hN j => by subst hN; exact config_mem_of_ofSnapshot snapshot j
  exact config_eq_of_hostname snapshot (key network (by unfold network; rfl) i) hlt hu hname

end FatTree.Exits.K20.Proof
