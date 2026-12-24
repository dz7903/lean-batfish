import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Origin
import experiments.fattree.runs.trial.Lemmas

/-!
# Facts about the structure of the network, checked by computation

Topology and configuration facts that mention no BGP route: router indices, the
configurations of the snapshot, the processes the routers run, their sessions, and the
connected routes of their interfaces.
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxRecDepth 100000

/-- The checks on router `i`. -/
def routerOk (i : Fin network.size) : Bool :=
  let r := network.routers[i.1]'i.2
  r.index == i.1 &&
  r.base.all (fun y => outsideB block y.network ||
    (role i.1 == .E00 && y.bgp.isNone && !y.generated)) &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.announcements.isEmpty &&
  r.externalPeers.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.bgpLinks.all (fun l => !l.session.reverse.additionalPaths &&
    l.session.reverse.advertiseInactive &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
    decide (l.sender < network.size) && l.sender != i.1 &&
    r.base.any (fun c => c.network == Prefix.make l.session.remoteIp c.network.len &&
      c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding)) &&
  decide (i.1 < snapshot.configs.size) && uniqueHost snapshot (snapshot.configs[i.1]!).hostname &&
  r.config.hostname == (snapshot.configs[i.1]!).hostname

/-- The checks on `edge0_0`. -/
def e00Ok : Bool :=
  let r := network.routers[e00.1]'e00.2
  role e00.1 == .E00 && (List.finRange network.size).all (fun i => role i.1 != .E00 || i == e00) &&
  r.config.exportBgpFromBgpRib && (r.config.routingPolicies.find? redistName).isSome &&
  (match r.bgp with
    | some p => p.redistributionPolicy == some redistName && p.independentNetworkPolicy.isNone
    | none => false) &&
  r.base.any (fun c => c.network == FatTree.dst && c.protocol == .connected && c.bgp.isNone &&
    !c.generated && c.admin == 0 && c.metric == 0 && !c.nonRouting)


theorem routerOk_all : ∀ i, routerOk i = true := by native_decide


theorem e00Ok_eq : e00Ok = true := by native_decide


theorem stepCheck_eq : network.stepCheck = true := by native_decide

end FatTree.Irregular.K12.Proof
