import experiments.fattree.runs.trial.Iface

/-!
# Structural facts about the network

Facts about the topology and the configurations, checked by computation. None mentions a
route other than the routers' base routes (their interfaces), which are configuration
literals.
-/

namespace FatTree.Plain.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged FatTree

attribute [local irreducible] FatTree.Plain.K20.network

/-- The router that originates the destination. -/
abbrev o : Nat := 300

/-- The checks on router `i`, other than those on its links. -/
def routerOkB (i : Nat) (r : Router) : Bool :=
  r.index == i && r.externalPeers.isEmpty && r.announcements.isEmpty &&
  r.addPathSessions.isEmpty && r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty &&
  r.isisLinks.isEmpty && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospfLocal.isEmpty && r.isisLocal1.isEmpty && r.isisLocal2.isEmpty &&
  r.config.exportBgpFromBgpRib && r.config.keepsAdmin &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.base.all (fun c => c.admin != 0 || !c.nonForwarding) &&
  r.base.all (fun c => c.network != dst || (i == o && c.protocol == .connected &&
    c.bgp.isNone && !c.generated && c.metric == 0 && c.tag == -1 && c.admin == 0 &&
    !c.nonRouting && decide (c.nextHop = .iface "GigabitEthernet1/0" none))) &&
  (i != o || r.base.any (fun c => c.network == dst && c.admin == 0 && c.metric == 0 &&
    !c.nonRouting)) &&
  ((dist i == 0) == (i == o)) &&
  r.config.hostname == (configAt snapshot i).hostname &&
  uniqueHost snapshot (configAt snapshot i).hostname

/-- The checks on a link of router `i`. -/
def linkOkB (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  l.sender < network.size && l.sender != i && !l.session.reverse.additionalPaths &&
  l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
  1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session) &&
  r.base.any (fun c => c.network == Prefix.make l.session.remoteIp c.network.len &&
    !c.nonRouting && c.admin == 0 && c.metric == 0) &&
  r.bgpLinks.all (fun l' => l.session.remoteIp != l'.session.remoteIp || l.sender == l'.sender)

def allRoutersOkB : Bool :=
  (List.range network.size).all fun i =>
    match network.routers[i]? with
    | some r => routerOkB i r && r.bgpLinks.all (linkOkB i r)
    | none => true

theorem allRoutersOk : allRoutersOkB = true := by native_decide

theorem routers_ok (i : Fin network.size) : routerOkB i.val network.routers[i] = true := by
  have h := allRoutersOk
  simp only [allRoutersOkB, List.all_eq_true, List.mem_range] at h
  have := h i.val i.isLt
  simp only [Fin.getElem?_fin, Array.getElem?_eq_getElem i.isLt, Bool.and_eq_true] at this
  exact this.1

theorem links_ok (i : Fin network.size) : ∀ l ∈ network.routers[i].bgpLinks,
    linkOkB i.val network.routers[i] l = true := by
  have h := allRoutersOk
  simp only [allRoutersOkB, List.all_eq_true, List.mem_range] at h
  have := h i.val i.isLt
  simp only [Fin.getElem?_fin, Array.getElem?_eq_getElem i.isLt, Bool.and_eq_true,
    Array.all_eq_true'] at this
  exact this.2

theorem step_check : network.stepCheck = true := by native_decide

end FatTree.Plain.K20.Trial
