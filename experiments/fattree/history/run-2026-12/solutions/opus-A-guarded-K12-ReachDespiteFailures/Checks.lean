import experiments.fattree.runs.trial.Defs

/-!
# Facts about the network, by evaluation
-/

namespace FatTree.Guarded.K12.Sol

open LeanBatfish LeanBatfish.Model FatTree

/-- Each router's index is its position, it has no session with itself, and every session's
sender is a router of the network running BGP, sends without add-path and advertises inactive
routes. -/
def sessionsB : Bool :=
  (List.range network.size).all fun i =>
    let r := network.routers.getD i default
    r.index == i && r.bgpLinks.all fun l =>
      l.sender != i && l.sender < network.size &&
      (match network.routers[l.sender]? with
        | some k => k.bgp.isSome
        | none => false) &&
      !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive

/-- What `bgpCandidates_admin` needs, with distance 20, and no peers outside the network. -/
def adminB : Bool :=
  network.routers.all fun r =>
    r.config.keepsAdmin && r.announcements.isEmpty && r.externalPeers.isEmpty &&
    (match r.bgp with
      | some p => p.aggregates.isEmpty
      | none => false) &&
    r.bgpLinks.all fun l => decide (20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))

/-- Connected routes are routing routes. -/
def baseB : Bool := network.routers.all fun r => r.base.all fun c => !c.nonRouting

/-- `edge0_0` has a connected route for the destination, and redistributes each routing route
of its `U` in the block with its `network` statements into a route for the destination. -/
def originB : Bool :=
  match network.routers[e00]? with
  | none => false
  | some r =>
    r.index == e00 && r.config.exportBgpFromBgpRib && r.base.any (·.network == dst) &&
    match r.bgp with
    | none => false
    | some p =>
      match p.redistributionPolicy.bind r.config.routingPolicies.find? with
      | none => false
      | some pol =>
        (U e00).all fun x => !blk x.network || x.nonRouting ||
          match Bgp.redistribute r.config p pol .redistribute x with
          | .ok (some y) => y.network == dst
          | _ => false

/-- In every group, every edge router is reached from `edge0_0`. -/
def reachB : Bool :=
  let Rs := (List.range 6).map fun g => reachL g 4
  Rs.length == 6 && Rs.all fun R =>
    (List.finRange network.size).all fun j => !decide (tier (hostOf network j) = some 0) || R.contains j.val

theorem stepCheck_ok : network.stepCheck = true := by native_decide
theorem fwd_ok : network.routers.all fwdRouterB = true := by native_decide
theorem block_ok : network.routers.all (network.blockRouterCheck blk U menu) = true := by
  native_decide
theorem sessions_ok : sessionsB = true := by native_decide
theorem admin_ok : adminB = true := by native_decide
theorem base_ok : baseB = true := by native_decide
theorem origin_ok : originB = true := by native_decide
theorem reach_ok : reachB = true := by native_decide

end FatTree.Guarded.K12.Sol
