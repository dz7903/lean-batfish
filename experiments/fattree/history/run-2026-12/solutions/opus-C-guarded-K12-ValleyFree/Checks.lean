import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Lists

/-!
# Checks on the structure of the network

Facts that mention no route of the run: the topology, the configurations' literals, the tiers
of the AS paths of the interfaces. Each is a Boolean function evaluated once (`checks_ok`).
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model

/-- The destination's block. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- The order of the roles along the routes to the destination. -/
def depth : Role → Nat
  | .e00 => 0 | .a0 => 1 | .c _ => 2 | .e0 => 2 | .a _ => 3 | .e _ => 4 | .none => 0

/-- The tiers along an AS path at router `v`, as `FatTree.pathTiers` computes them. -/
def tiersOf (v : Fin network.size) (p : AsPath) : Option (List Nat) := do
  let ts ← p.toList.reverse.mapM fun s =>
    match s.asns.toList, s.confederation with
    | [a], false => FatTree.tierOfAs network a
    | _, _ => none
  let t ← FatTree.tier (FatTree.hostOf network v)
  pure (ts ++ [t])

theorem pathTiers_eq (v : Fin network.size) (r : Route) :
    FatTree.pathTiers network v r = tiersOf v r.asPath := rfl

/-- The list climbs, then descends. -/
def upDownB (ts : List Nat) : Bool :=
  (List.range (ts.length + 1)).any fun k =>
    decide ((ts.take k).Pairwise (· ≤ ·)) && decide ((ts.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of {ts : List Nat} (h : upDownB ts = true) : FatTree.UpThenDown ts := by
  simp only [upDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨_, _, (List.take_append_drop k ts).symm, h1, h2⟩

/-- The AS path of single ASes `l` is valley-free at router `v`. -/
def vfCheck (v : Nat) (l : List Nat) : Bool :=
  if h : v < network.size then
    match tiersOf ⟨v, h⟩ (l.map AsSet.single).toArray with
    | some ts => upDownB ts
    | none => false
  else false

/-- Router `r`'s base routes include, for the address `ip`, a connected route of distance and
metric 0. -/
def connOk (r : Router) (ip : Ip) : Bool :=
  r.base.any fun y => y.network == Prefix.make ip y.network.len && y.admin == 0 &&
    y.metric == 0 && !y.nonRouting && !y.nonForwarding

/-- The checks on router `v`. -/
def routerCheck (v : Nat) : Bool :=
  let r := network.routers[v]!
  r.index == v &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  r.ospf.isNone && r.isis.isNone &&
  r.announcements.all (outsideB block ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.externalPeers.isEmpty &&
  r.bgpLinks.all (fun l => decide (l.sender < network.size) && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
    connOk r l.session.remoteIp) &&
  r.base.all (fun y => outsideB block y.network ||
    (y.bgp.isNone && !y.generated && y.protocol == .connected && v == 108)) &&
  roleOf v != .none && (roleOf v == .e00) == (v == 108) &&
  (v == 108 || (r.bgpLinks.any (·.sender == parentOf v) &&
    depth (roleOf (parentOf v)) + 1 == depth (roleOf v))) &&
  (roleOf v == .e00 || (listsOf (roleOf v)).all (· != [])) &&
  (listsOf (roleOf v)).all (vfCheck v)

/-- What `edge0_0` originates: its BGP process and its configuration. -/
def e00Check : Bool :=
  (match network.routers[108]!.bgp with
    | some p => p.routerId == ⟨2886729770⟩ && p.ebgpAdminCost == 20 &&
        p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
        p.independentNetworkPolicy == none && p.aggregates.isEmpty
    | none => false) &&
  network.routers[108]!.config.exportBgpFromBgpRib &&
  network.routers[108]!.announcements.isEmpty &&
  (snapshot.configs[108]!.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").isSome &&
  network.routers[108]!.config.hostname == "edge0_0" &&
  snapshot.configs[108]!.hostname == "edge0_0" &&
  uniqueHost snapshot "edge0_0" &&
  network.routers[108]!.base.any (fun y => y.network == FatTree.dst && y.bgp.isNone &&
    !y.generated && y.admin == 0 && y.metric == 0 && !y.nonRouting &&
    y.protocol == .connected)

def allChecks : Bool :=
  network.size == 180 && snapshot.configs.size == 180 && network.stepCheck &&
  (List.range 180).all routerCheck && e00Check

theorem checks_ok : allChecks = true := by native_decide

end FatTree.Guarded.K12.Trial
