import experiments.fattree.runs.trial.Defs

/-!
# Facts about the topology and the configurations, checked by computation

None of these checks mentions a route that a router learns: they are about the routers'
indices, sessions, processes, the networks of their configured routes, and the configurations
the snapshot gives them.
-/

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

theorem size_eq : network.size = 180 := by native_decide

/-- The router of index `v`. -/
abbrev R (v : Nat) : Router := network.routers[v]!

/-- Outside the block. -/
abbrev out (rs : Array Route) : Bool := rs.all (outsideB block ·.network)

/-- Processes, tables and routes that play no part. -/
def cProc (v : Nat) : Bool :=
  (R v).index == v && (R v).ospf.isNone && (R v).isis.isNone && (R v).ospfLinks.isEmpty &&
  (R v).isisLinks.isEmpty && (R v).externalPeers.isEmpty && (R v).announcements.all (outsideB block ·.network) &&
  out (R v).conditionalStatics && (R v).vrf.generatedRoutes.all (outsideB block ·.network) && out (R v).ospfLocal &&
  out (R v).isisLocal1 && out (R v).isisLocal2 &&
  (match (R v).bgp with
    | some p => p.aggregates.all (outsideB block ·.network) && !(p.multipathEbgp || p.multipathIbgp)
    | none => false)

/-- The sessions. -/
def cLinks (v : Nat) : Bool :=
  (R v).bgpLinks.all (fun l => decide (l.sender < 180) && l.sender != v &&
    !l.session.reverse.additionalPaths && l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
    l.session.reverse.advertiseInactive && (R l.sender).bgp.isSome) &&
  decide (((R v).bgpLinks.toList.map (·.session.remoteIp)).Nodup) &&
  decide (((R v).bgpLinks.toList.map (·.sender)).Nodup)

/-- Every neighbor's address is in a connected subnet of the router. -/
def cConn (v : Nat) : Bool :=
  (R v).bgpLinks.all fun l => (R v).base.any fun b => !b.nonRouting && !b.nonForwarding &&
    b.admin == 0 && b.metric == 0 && b.network == Prefix.make l.session.remoteIp b.network.len

/-- The configured routes for the destination: only `edge0_0`'s connected subnet. -/
def cBase (v : Nat) : Bool :=
  if dist v == 0 then
    (R v).base.all (fun b => b.network != FatTree.dst || (b.bgp.isNone && !b.generated &&
      !b.nonRouting && b.admin == 0 && b.metric == 0 && b.protocol == .connected)) &&
    (R v).base.any (fun b => b.network == FatTree.dst)
  else out (R v).base

/-- The router's configuration is the snapshot's configuration of its hostname. -/
def cHost (v : Nat) : Bool :=
  decide (v < snapshot.configs.size) &&
  (R v).config.hostname == snapshot.configs[v]!.hostname &&
  uniqueHost snapshot snapshot.configs[v]!.hostname

/-- Distances: only `edge0_0` is at distance 0, and every other router has a parent. -/
def cDist (v : Nat) : Bool :=
  (dist v == 0) == (v == 108) && (v == 108 || (parentLink (R v)).isSome)

/-- The BGP process of `edge0_0`. -/
def cE : Bool :=
  match (R 108).bgp with
  | some p => p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
    p.independentNetworkPolicy == none && p.routerId == ⟨2886729770⟩ && p.ebgpAdminCost == 20
  | none => false

theorem cE_ok : cE = true := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

def cAll (v : Nat) : Bool := cProc v && cLinks v && cConn v && cBase v && cHost v && cDist v

theorem cAll_range : (List.range 180).all cAll = true := by native_decide

theorem cAll_of (i : Fin network.size) : cAll i.val = true := by
  have h := List.all_eq_true.mp cAll_range i.val (List.mem_range.mpr (size_eq ▸ i.isLt))
  exact h

end FatTree.Plain.K12.Trial
