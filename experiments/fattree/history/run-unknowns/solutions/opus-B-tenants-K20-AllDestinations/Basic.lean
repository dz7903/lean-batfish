import experiments.fattree.spec.tenants.k20.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib
import experiments.fattree.runs.trial.StepOk2

/-!
# Facts about one router's update in the fat tree, for any destination
-/

namespace FatTree.Tenants.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

attribute [local irreducible] FatTree.Tenants.K20.network


/-- Checks on the network that do not depend on the destination. -/
def routerFactsB (r : Router) : Bool :=
  r.ospf.isNone && r.ospfLinks.isEmpty && r.isis.isNone && r.isisLinks.isEmpty &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.announcements.isEmpty &&
  r.externalPeers.isEmpty && r.config.keepsAdmin && r.config.exportBgpFromBgpRib &&
  r.base.all (fun y => !y.nonForwarding) &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath && p.aggregates.isEmpty
    | none => false) &&
  r.bgpLinks.all fun l =>
    decide (l.sender < network.size) && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    decide (1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) &&
    r.base.any fun y => y.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ &&
      y.admin == 0 && y.metric == 0 && !y.nonRouting

def globalB : Bool :=
  network.stepCheck2 && (List.finRange network.size).all fun i =>
    (network.routers[i.val]'i.isLt).index == i.val && routerFactsB (network.routers[i.val]'i.isLt)

end FatTree.Tenants.K20.Trial
