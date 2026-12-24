import experiments.fattree.runs.trial.Iface
import LeanBatfishLib

/-!
# Facts about the network's structure, checked by computation

What the proof reads from the configurations and the topology: router indices, that updates do
not fail (`Network.routerOkB`), that nothing but BGP carries the destination, the sessions'
settings, the connected routes that resolve the sessions' next hops, and the roles. None of
these facts is about the routes BGP carries.
-/

namespace FatTree.Guarded.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The block: the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-- The index of `edge0_0`. -/
def e00 : Nat := 300

/-- A base route that resolves next hops in `p`. -/
def resolvesIn (ip : Ip) (b : Route) : Bool :=
  !b.nonRouting && !b.nonForwarding && b.admin == 0 && b.metric == 0 &&
    b.network == Prefix.make ip b.network.len

/-- A base route in the block: `edge0_0`'s connected route. -/
def baseOk (i : Nat) (b : Route) : Bool :=
  !blk b.network || (i == e00 && b.bgp.isNone && !b.generated && b.metric == 0 && b.admin == 0 &&
    !b.nonRouting && b.protocol == .connected)

/-- The facts about link `l` of router `i`. -/
def linkFacts (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  decide (l.sender < network.size) && l.sender != i && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
    r.base.any (resolvesIn l.session.remoteIp)

/-- The facts about router `i`. -/
def routerFacts (i : Nat) : Bool :=
  let r := network.routers[i]!
  r.index == i && network.routerOkB r &&
    r.conditionalStatics.all (outsideB blk ·.network) &&
    r.vrf.generatedRoutes.all (outsideB blk ·.network) &&
    r.ospfLocal.all (outsideB blk ·.network) && r.isisLocal1.all (outsideB blk ·.network) &&
    r.isisLocal2.all (outsideB blk ·.network) && r.ospf.isNone && r.isis.isNone &&
    r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
    r.announcements.all (outsideB blk ·.network) && r.externalPeers.isEmpty &&
    r.config.exportBgpFromBgpRib &&
    (match r.bgp with
      | some p => p.aggregates.all (outsideB blk ·.network) && !(Bgp.ribSettings p).multipath
      | none => false) &&
    r.bgpLinks.all (linkFacts i r) && r.base.all (baseOk i) &&
    ((roleOf i == .e00) == (i == e00)) &&
    decide (i < snapshot.configs.size) &&
    uniqueHost snapshot r.config.hostname &&
    r.config.hostname == (snapshot.configs[i]!).hostname

theorem routerFacts_all : ∀ i : Fin network.size, routerFacts i.val = true := by
  native_decide

/-- `edge0_0`: its role, its connected route for the destination, and its origination. -/
def e00Facts : Bool :=
  let r := network.routers[e00]!
  decide (e00 < network.size) && roleOf e00 == .e00 &&
    r.base.any (fun b => blk b.network) &&
    (r.config.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").isSome &&
    (match r.bgp with
      | some p => bgpOrigination r.config p ==
          [(some "~BGP_REDISTRIBUTION_POLICY:default~", .redistribute), (none, .network)]
      | none => false)

theorem e00Facts_ok : e00Facts = true := by native_decide

/-- Every router but `edge0_0` has a neighbor that delivers it the destination. -/
def parentsOk : Bool :=
  (List.finRange network.size).all fun v => roleOf v == .e00 ||
    (network.routers[v.val]!).bgpLinks.any fun l =>
      decide (l.sender < network.size) && delivers (roleOf l.sender) (roleOf v)

theorem parentsOk_ok : parentsOk = true := by native_decide

theorem size_eq : network.size = 500 := by native_decide

end FatTree.Guarded.K20.Sol
