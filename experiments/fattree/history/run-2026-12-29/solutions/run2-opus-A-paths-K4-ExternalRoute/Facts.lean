import experiments.fattree.runs.trial.Defs

/-!
# Facts about the 4-pod fat tree, computed on the model
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

/-- Every router passes the check under which its updates never fail. -/
theorem stepCheck : network.stepCheck = true := by native_decide

/-- The routes every router configures, its OSPF, IS-IS and BGP settings. -/
def routerShapeB (r : Router) : Bool :=
  r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.announcements.isEmpty &&
  (match r.bgp with
    | some pr => !(Bgp.ribSettings pr).multipath && pr.aggregates.isEmpty
    | none => false) &&
  r.base.all (fun c => fabricBlocks.any (·.containsPrefix c.network))

theorem routerShape : network.routers.all routerShapeB = true := by native_decide

/-- A connected route of `r` for the /31 that contains `ip`. -/
def connectedForB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun c => !c.nonRouting && !c.nonForwarding && c.admin == 0 && c.metric == 0 &&
    c.network == Prefix.make ip ⟨31, by decide⟩

def resolvesB (r : Router) : Bool :=
  r.bgpLinks.all (fun l => connectedForB r l.session.remoteIp) &&
  r.externalPeers.all (fun e => connectedForB r e.1)

theorem resolves : network.routers.all resolvesB = true := by native_decide

end FatTree.Paths.K4.Trial

namespace FatTree.Paths.K4.Trial
open LeanBatfish LeanBatfish.Model FatTree

theorem index_eq : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide

/-- The sessions on which routers send: no add-path, no routes generated for the neighbor. -/
def sendsB (r : Router) : Bool :=
  r.bgpLinks.all fun l => !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    (match network.routers[l.sender]? with
      | some k => k.bgp.isSome
      | none => false)

theorem sends : network.routers.all sendsB = true := by native_decide

end FatTree.Paths.K4.Trial

namespace FatTree.Paths.K4.Trial
open LeanBatfish LeanBatfish.Model FatTree

/-- The fabric's sessions: eBGP, with communities sent, between ASes of the fabric. -/
def sessionsB (r : Router) : Bool :=
  r.bgpLinks.all (fun l => l.session.isEbgp && l.session.reverse.localEnd.af.capabilities.sendCommunity &&
    decide (4200000000 ≤ l.session.reverse.localAs) && decide (l.session.reverse.localAs < 10000000000)) &&
  r.externalPeers.all (fun e => e.2.isEbgp)

theorem sessions : network.routers.all sessionsB = true := by native_decide

end FatTree.Paths.K4.Trial

namespace FatTree.Paths.K4.Trial
open LeanBatfish LeanBatfish.Model FatTree

/-- Every session with the WAN has an import policy. -/
def wanPolicyB (r : Router) : Bool :=
  r.externalPeers.all fun e => (e.2.localEnd.af.importPolicy.bind r.config.routingPolicies.find?).isSome

theorem wanPolicy : network.routers.all wanPolicyB = true := by native_decide

end FatTree.Paths.K4.Trial

namespace FatTree.Paths.K4.Trial
open LeanBatfish LeanBatfish.Model FatTree

/-- Only cores have peers outside the network. -/
theorem wanCore : ∀ i : Fin network.size, network.routers[i].externalPeers.size ≠ 0 →
    tier (hostOf network i) = some 2 := by native_decide

end FatTree.Paths.K4.Trial
