import experiments.fattree.runs.trial.Defs
/-!
# Structural facts about the network, by computation

Facts about the topology and the configurations that mention no route of the destination.
-/
namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model

/-- The block of the proof: the destination prefix. -/
def block (p : Prefix) : Bool := p == dst

theorem size_eq : network.size = 20 := by native_decide

theorem index_eq : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide

theorem hosts : ∀ i : Fin network.size, ∃ h : i.val < snapshot.configs.size,
    uniqueHost snapshot snapshot.configs[i.val].hostname = true ∧
    network.routers[i].config.hostname = snapshot.configs[i.val].hostname := by native_decide

/-- Router `i`'s configuration is the snapshot's `i`-th. -/
theorem config_eq (i : Fin network.size) :
    network.routers[i].config = Staged.configAt snapshot i.val := by
  obtain ⟨hlt, hu, hn⟩ := hosts i
  rw [Staged.configAt_eq, getElem!_pos snapshot.configs i.val hlt]
  exact config_eq_of_hostname snapshot (config_mem_of_ofSnapshot snapshot i) hlt hu hn

end FatTree.Open.K4.Proof

namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model

/-- The checks of a router's update that mention no route of the destination. -/
def structOk (i : Nat) (r : Router) : Bool :=
  r.base.all (fun y => outsideB block y.network || (i == 12 && y.bgp.isNone && !y.generated)) &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.announcements.all (outsideB block ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.config.exportBgpFromBgpRib &&
  r.bgpLinks.all (fun l => !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
    decide (l.sender < network.size) && l.sender != i &&
    r.base.any fun c => !c.nonRouting && c.admin == 0 && c.metric == 0 && !c.nonForwarding &&
      c.network == Prefix.make l.session.remoteIp c.network.len) &&
  r.externalPeers.all (fun e => Staged.rejectsNet dst r.config e.2)

theorem struct_ok : ∀ i : Fin network.size, structOk i.val network.routers[i] = true := by
  native_decide

theorem edge_ge (i : Fin network.size) (h : IsEdge network i) : 12 ≤ i.val := by
  revert i; unfold IsEdge; native_decide

end FatTree.Open.K4.Proof

namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model

theorem facts12 : ∃ h : 12 < network.size,
    (match network.routers[12].bgp with
      | some p => p.routerId == ⟨2886729734⟩ && p.ebgpAdminCost == 20 &&
          p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
          p.independentNetworkPolicy.isNone
      | none => false) = true ∧
    network.routers[12].externalPeers.isEmpty = true ∧
    network.routers[12].base.any (fun c => c.network == dst && c.bgp.isNone && !c.generated &&
      c.protocol == .connected && !c.nonRouting && c.admin == 0 && c.metric == 0) = true := by
  native_decide

theorem cb_links : cbLinks.all (fun e => decide (e.2 < network.size) && e.2 != 12 &&
    decide (e.1 < network.size) && e.1 != e.2 &&
    network.routers[e.2]!.bgpLinks.any (·.sender == e.1)) = true := by native_decide

end FatTree.Open.K4.Proof
