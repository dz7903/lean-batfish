import experiments.fattree.runs.trial.Orig

/-!
# Facts about the topology and the configurations, by computation

None of these mentions a route the network carries: they are about the routers' sessions,
their configured (connected) routes and processes, and the snapshot's configurations.
-/

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The block: the destination. -/
def blk (p : Prefix) : Bool := p == dst

/-- The checks on router `i`. -/
def routerChk (i : Nat) (r : Router) : Bool :=
  r.index == i &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath && p.aggregates.all (outsideB blk ·.network)
    | none => false) &&
  r.ospf.isNone && r.isis.isNone && r.externalPeers.isEmpty &&
  r.conditionalStatics.all (outsideB blk ·.network) &&
  r.vrf.generatedRoutes.all (outsideB blk ·.network) &&
  r.ospfLocal.all (outsideB blk ·.network) &&
  r.isisLocal1.all (outsideB blk ·.network) && r.isisLocal2.all (outsideB blk ·.network) &&
  r.announcements.all (outsideB blk ·.network) &&
  r.base.all (fun y => outsideB blk y.network ||
    (i == 1200 && y.bgp.isNone && !y.generated && y.protocol == .connected && y.admin == 0 &&
      y.metric == 0 && !y.nonRouting)) &&
  r.bgpLinks.all (fun l => decide (l.sender < network.size) && l.sender != i &&
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
    r.base.any (fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding &&
      c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩) &&
    r.bgpLinks.all (fun l' => l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender)) &&
  decide (i < snapshot.configs.size) && uniqueHost snapshot snapshot.configs[i]!.hostname &&
  r.config.hostname == snapshot.configs[i]!.hostname &&
  ((kind i == 0) == (i == 1200))

/-- All the checks. -/
def allChkN (N : Network) : Bool :=
  (List.finRange N.size).all fun i => routerChk i.val N.routers[i]

def allChk : Bool := allChkN network

theorem allChk_ok : allChk = true := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem size_eq : network.size = 2000 := by native_decide

theorem bgpO1 : network.routers[1200]!.bgp.map (·.redistributionPolicy) =
    some (some "~BGP_REDISTRIBUTION_POLICY:default~") := by native_decide

theorem bgpO2 : network.routers[1200]!.bgp.map (·.independentNetworkPolicy) = some none := by
  native_decide

theorem kind1200 : kind 1200 = 0 := by native_decide

theorem baseO : ∃ c ∈ network.routers[1200]!.base, c.network = dst ∧ c.bgp = none ∧
    c.generated = false ∧ c.protocol = .connected := by native_decide

theorem polO : ((configAt snapshot 1200).routingPolicies.find?
    "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true := by native_decide

theorem routerChk_ofN {N : Network} (h : allChkN N = true) (i : Fin N.size) :
    routerChk i.val N.routers[i] = true := by
  simp only [allChkN, List.all_eq_true] at h
  exact h i (List.mem_finRange i)

end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40.Sol
open LeanBatfish LeanBatfish.Model
attribute [local irreducible] network in
theorem routerChk_of (i : Fin network.size) : routerChk i.val network.routers[i] = true :=
  routerChk_ofN allChk_ok i
end FatTree.Plain.K40.Sol
