import experiments.fattree.runs.trial.Defs

/-!
# Facts about the structure of the network

Checked by computation: they mention the topology and configuration literals, no route of a
run.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The destination's block. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

theorem inBlock_iff {r : Route} : InBlock blk r ↔ r.network = FatTree.dst := by
  simp [InBlock, blk]

theorem size_eq : network.size = 20 := by native_decide

/-- A check of every router. -/
def allRouters (f : Nat → Router → Bool) : Bool :=
  (List.finRange network.size).all fun i => f i.val network.routers[i]

theorem of_allRouters {f : Nat → Router → Bool} (h : allRouters f = true) (i : Fin network.size) :
    f i.val network.routers[i] = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

theorem chk_index : allRouters (fun i r => r.index == i) = true := by native_decide

theorem chk_host : allRouters (fun i r => decide (i < snapshot.configs.size) &&
    r.config.hostname == (snapshot.configs[i]!).hostname &&
    uniqueHost snapshot (snapshot.configs[i]!).hostname) = true := by native_decide

theorem chk_igp : allRouters (fun _ r => r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty &&
    r.isisLinks.isEmpty) = true := by native_decide

theorem chk_outside : allRouters (fun _ r => r.conditionalStatics.all (outsideB blk ·.network) &&
    r.vrf.generatedRoutes.all (outsideB blk ·.network) && r.ospfLocal.all (outsideB blk ·.network) &&
    r.isisLocal1.all (outsideB blk ·.network) && r.isisLocal2.all (outsideB blk ·.network) &&
    r.announcements.all (outsideB blk ·.network)) = true := by native_decide

theorem chk_empty : allRouters (fun _ r => r.conditionalStatics.isEmpty &&
    r.vrf.generatedRoutes.isEmpty && r.announcements.isEmpty && r.externalPeers.isEmpty &&
    r.config.exportBgpFromBgpRib && r.config.keepsAdmin) = true := by native_decide

/-- The base routes are forwarding and routing routes; in the block only `edge0_0` has one, its
connected route. -/
theorem chk_base : allRouters (fun i r =>
    r.base.all (fun y => y.nonForwarding == false && y.nonRouting == false && y.admin == 0 && y.metric == 0) &&
    r.base.all (fun y => !blk y.network ||
      (i == 12 && y.bgp.isNone && y.protocol == .connected && !y.generated))) = true := by
  native_decide

theorem chk_base12 : network.routers[12]!.base.any (fun y => blk y.network) = true := by
  native_decide

theorem chk_bgp : allRouters (fun _ r => match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) = true := by native_decide

theorem chk_links : allRouters (fun i r => r.bgpLinks.all fun l =>
    decide (l.sender < 20) && l.sender != i &&
    !l.session.reverse.additionalPaths && !l.session.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) = true := by
  native_decide

/-- Every neighbor's address is on a /31 the router is connected to. -/
theorem chk_nexthop : allRouters (fun _ r => r.bgpLinks.all fun l =>
    r.base.any (fun y => y.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩)) = true := by
  native_decide

/-- A router hears different neighbors from different addresses. -/
theorem chk_remote : allRouters (fun _ r => r.bgpLinks.all fun l => r.bgpLinks.all fun l' =>
    l'.sender == l.sender || l'.session.remoteIp != l.session.remoteIp) = true := by
  native_decide

end FatTree.Plain.K4.Sol
