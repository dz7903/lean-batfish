import experiments.fattree.runs.trial.Table
import experiments.fattree.runs.trial.Lemmas

/-!
# Facts about the topology and the configurations, by computation

None of these mentions a route a router learns: the indices of the routers, their sessions,
their configured (connected, static, generated) routes, their processes and settings.
-/

namespace FatTree.Guarded.K40.Sol

set_option maxRecDepth 1000000

attribute [local irreducible] FatTree.Guarded.K40.network FatTree.Guarded.K40.snapshot

open LeanBatfish LeanBatfish.Model

/-- The destination block. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-- `edge0_0`'s redistribution policy, which its `network` statements compile to. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

/-- The checks on one router. -/
def routerOkB (r : Router) : Bool :=
  -- Configured routes: outside the block, except `edge0_0`'s connected server subnet.
  r.base.all (fun y => !blk y.network ||
    (roleAt r.index == .e00 && !y.generated && y.bgp.isNone && y.protocol == .connected)) &&
  (roleAt r.index != .e00 || r.base.any (fun y => y.network == FatTree.dst && !y.nonRouting)) &&
  (roleAt r.index == .e00 || r.base.all (outsideB blk ·.network)) &&
  r.conditionalStatics.all (outsideB blk ·.network) &&
  r.vrf.generatedRoutes.all (outsideB blk ·.network) &&
  r.ospfLocal.all (outsideB blk ·.network) &&
  r.isisLocal1.all (outsideB blk ·.network) &&
  r.isisLocal2.all (outsideB blk ·.network) &&
  r.ospf.isNone && r.isis.isNone &&
  r.announcements.all (outsideB blk ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB blk ·.network) && !(Bgp.ribSettings p).multipath &&
        (roleAt r.index != .e00 ||
          (p.redistributionPolicy == some redistName && p.independentNetworkPolicy.isNone &&
           p.routerId == ⟨2886730148⟩))
    | none => false) &&
  r.externalPeers.isEmpty &&
  r.config.exportBgpFromBgpRib &&
  roleAt r.index != .other &&
  fwdRouterB r &&
  r.bgpLinks.all (fun l => decide (l.sender < network.size) && l.sender != r.index &&
    !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
    r.base.any (fun c => !c.nonRouting && !c.nonForwarding &&
      c.network == Prefix.make l.session.remoteIp c.network.len))

def c1 : Bool := decide (network.size = 2000)
def c2 : Bool := (List.range network.size).all (fun i => decide ((network.routers[i]!).index = i) &&
    decide ((roleAt i = .e00) ↔ (i = 1200)))
def c3 : Bool := network.routers.all routerOkB
def c4 : Bool := network.stepCheck
def c5 : Bool := decide ((network.routers[1200]!).config.hostname = "edge0_0") &&
  decide ((snapshot.configs[1200]!).hostname = "edge0_0") && uniqueHost snapshot "edge0_0" &&
  decide (1200 < snapshot.configs.size)
/-- All the checks. -/
def allChecks : Bool := c1 && c2 && c3 && c4 && c5

set_option maxRecDepth 100000 in
theorem allChecks_true : allChecks = true := by native_decide

end FatTree.Guarded.K40.Sol
