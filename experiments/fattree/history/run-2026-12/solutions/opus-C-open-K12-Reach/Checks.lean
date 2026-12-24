import experiments.fattree.runs.trial.Orig
import LeanBatfishLib.Lemmas.Model.StepOk
import LeanBatfishLib.Lemmas.Forwarding.Usable
import LeanBatfishLib.Lemmas.Forwarding.Resolution
import LeanBatfishLib.Smt.Keeps
import LeanBatfishLib.Smt.Bridge
import LeanBatfishLib.Smt.Staged.Link

/-!
# Structural facts about the network, by computation

The topology and the configurations: which router is `edge0_0`, that no router runs OSPF or
IS-IS or has conditional statics or generated routes, that the only configured routes in the
block are `edge0_0`'s connected route for `dst`, that every session's link subnet is connected,
that no session uses add-path, that the cores' sessions with the WAN refuse `dst`
(`rejectsNet`, a check on the import policy alone), that updates do not fail (`stepCheck`).
None of these facts is about the routes the network carries.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The block: the destination only. -/
def block (p : Prefix) : Bool := p == dst

theorem inBlock_iff {r : Route} : InBlock block r ↔ r.network = dst := by
  simp [InBlock, block]

/-- The subnet of a link with a router at `ip`. -/
def linkPrefix (ip : Ip) : Prefix := Prefix.make ip ⟨31, by decide⟩

/-- The checks on a session of router `i`. -/
def linkCheck (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  decide (l.sender < network.size) && l.sender != i && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
    r.base.any (fun y => y.network == linkPrefix l.session.remoteIp && !y.nonRouting)

/-- The checks on router `i`. -/
def routerCheck (i : Nat) : Bool :=
  let r := network.routers[i]!
  r.index == i && fwdRouterB r && r.ospf.isNone && r.isis.isNone &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospfLocal.all (outsideB block ·.network) && r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) && r.announcements.all (outsideB block ·.network) &&
  r.base.all (fun y => !block y.network ||
    (roleOf i == .e00 && y.bgp.isNone && !y.generated && y.protocol == .connected)) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.externalPeers.all (fun e => rejectsNet dst r.config e.2) &&
  r.bgpLinks.all (linkCheck i r)

/-- The checks on `edge0_0`, router 108. -/
def e00Check : Bool :=
  let r := network.routers[108]!
  decide (108 < network.size) && decide (108 < snapshot.configs.size) &&
  (List.range network.size).all (fun i => roleOf i != .e00 || i == 108) &&
  roleOf 108 == .e00 &&
  r.base.any (fun y => y.network == dst && !y.nonRouting) &&
  r.config.hostname == snapshot.configs[108]!.hostname &&
  uniqueHost snapshot snapshot.configs[108]!.hostname &&
  decide (r.bgp = some p0) && c0.exportBgpFromBgpRib &&
  ((p0.redistributionPolicy).bind c0.routingPolicies.find?).isSome

/-- All the checks. -/
def allCheck : Bool :=
  network.stepCheck && (List.range network.size).all routerCheck && e00Check

theorem allCheck_ok : allCheck = true := by native_decide

end FatTree.Open.K12.Trial
