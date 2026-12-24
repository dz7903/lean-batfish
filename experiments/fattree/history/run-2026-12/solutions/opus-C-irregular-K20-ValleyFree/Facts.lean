import experiments.fattree.runs.trial.Iface

/-!
# Facts about the network's structure, checked by computation

The topology and configuration literals: indices, configurations, which tables the routers
have, which of their own routes are in the block of the destination, their sessions.
-/

namespace FatTree.Irregular.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-- The origin, `edge0_0`. -/
def originIdx : Nat := 300

/-- A connected route for the link to an address: a /31 of admin distance 0. -/
def linkRoute (ip : Ip) (y : Route) : Bool :=
  y.network == Prefix.make ip ⟨31, by decide⟩ && y.admin == 0 && y.metric == 0 &&
    !y.nonRouting && !y.nonForwarding

/-- The checks on router `i`. -/
def routerOkB (i : Nat) : Bool :=
  let r := network.routers[i]!
  r.index == i &&
  decide (i < snapshot.configs.size) &&
  r.config.hostname == (snapshot.configs[i]!).hostname &&
  uniqueHost snapshot (snapshot.configs[i]!).hostname &&
  (clsOf i == .o) == (i == originIdx) &&
  r.base.all (fun y => !blk y.network || (i == originIdx && y.bgp.isNone && !y.generated)) &&
  r.conditionalStatics.all (outsideB blk ·.network) &&
  r.vrf.generatedRoutes.all (outsideB blk ·.network) &&
  r.ospfLocal.all (outsideB blk ·.network) &&
  r.isisLocal1.all (outsideB blk ·.network) &&
  r.isisLocal2.all (outsideB blk ·.network) &&
  r.ospf.isNone && r.isis.isNone &&
  r.announcements.all (outsideB blk ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB blk ·.network) && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.externalPeers.isEmpty &&
  r.config.exportBgpFromBgpRib &&
  r.bgpLinks.all (fun l =>
    !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
    decide (l.sender < network.size) && l.sender != i &&
    r.base.any (linkRoute l.session.remoteIp))

theorem routers_ok : (List.range network.size).all routerOkB = true := by native_decide

theorem size_eq : network.size = 500 := by native_decide

/-- The origin's connected route for the destination. -/
def originOkB : Bool :=
  (network.routers[originIdx]!.base.any fun y =>
    y.network == FatTree.dst && y.admin == 0 && y.metric == 0 && !y.nonRouting &&
      y.bgp.isNone && !y.generated && y.protocol == .connected) &&
  (network.routers[originIdx]!.bgp.map (·.independentNetworkPolicy)) == some none &&
  (network.routers[originIdx]!.bgp.map (·.redistributionPolicy)) ==
    some (some "~BGP_REDISTRIBUTION_POLICY:default~")

theorem origin_ok : originOkB = true := by native_decide

end FatTree.Irregular.K20.Proof
