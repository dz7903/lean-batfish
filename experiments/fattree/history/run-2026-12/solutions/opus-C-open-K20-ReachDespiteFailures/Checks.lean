import experiments.fattree.runs.trial.Defs

/-!
# Facts about the structure of the network, checked by computation

None of these mentions a route a BGP session carries: they are about the topology, the
configurations' own routes (connected and local routes) and literals of the configurations.
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The structural facts the proof uses about router `r`, at position `i`. -/
def routerCheck (i : Nat) (r : Router) : Bool :=
  r.index == i && r.bgp.isSome &&
  r.ospfLinks.isEmpty && r.isisLinks.isEmpty && r.ospf.isNone && r.isis.isNone &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) && r.isisLocal2.all (outsideB block ·.network) &&
  r.announcements.all (outsideB block ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath
    | none => true) &&
  r.bgpLinks.all (fun l => decide (l.sender < network.size) && l.sender != i &&
    !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
    r.base.any (fun y => y.admin == 0 && y.metric == 0 && !y.nonRouting && !y.nonForwarding &&
      y.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩)) &&
  r.externalPeers.all (fun e => rejectsNet FatTree.dst r.config e.2) &&
  ((roleOf i == 0) == (i == 300)) &&
  r.base.all (fun y => outsideB block y.network ||
    (i == 300 && y.bgp.isNone && !y.generated && y.protocol == .connected && y.admin == 0 &&
      y.metric == 0 && !y.nonRouting))

/-- The facts about `edge0_0`, the origin. -/
def originCheck : Bool :=
  decide (300 < network.size) &&
  (match network.routers[300]? with
    | some r =>
      r.config.hostname == snapshot.configs[300]!.hostname &&
      uniqueHost snapshot snapshot.configs[300]!.hostname &&
      r.config.exportBgpFromBgpRib &&
      r.bgp.map (·.redistributionPolicy) == some (some "~BGP_REDISTRIBUTION_POLICY:default~") &&
      r.bgp.map (·.independentNetworkPolicy) == some none &&
      r.externalPeers.isEmpty && r.announcements.isEmpty &&
      r.bgpLinks.all (fun l => rejectsNet FatTree.dst r.config l.session) &&
      r.base.any (fun y => y.network == FatTree.dst)
    | none => false)

def allCheck : Bool :=
  network.stepCheck && originCheck && decide (300 < snapshot.configs.size) &&
  (List.range network.size).all fun i => match network.routers[i]? with
    | some r => routerCheck i r
    | none => false

theorem allCheck_ok : allCheck = true := by native_decide

theorem network_eq : network = Network.ofSnapshot snapshot := rfl

end FatTree.Open.K20.Sol
