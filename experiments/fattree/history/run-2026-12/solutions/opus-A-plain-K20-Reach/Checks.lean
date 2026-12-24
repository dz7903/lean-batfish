import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib
import experiments.fattree.runs.trial.PolicyLemma

/-!
# Facts about the fat tree with 20 pods (policy `plain`), checked by evaluation
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model

/-- The AS of `edge0_0`. -/
def originAs : Nat := 4200000200

/-- The distance, in hops, from the router with AS `a` to `edge0_0`, read off the AS number. -/
def asDist (a : Nat) : Nat :=
  if a = originAs then 0
  else if 4200100000 ≤ a then 2
  else
    let r := a - 4200000000
    if r % 1000 < 200 then (if r / 1000 = 0 then 1 else 3)
    else (if r / 1000 = 0 then 2 else 4)

theorem asDist_eq_zero {a : Nat} (h : asDist a = 0) : a = originAs := by
  unfold asDist at h
  split at h
  · assumption
  · split at h
    · cases h
    · simp only at h
      split at h <;> split at h <;> cases h

/-- The AS of router `i`. -/
def asOfR (i : Nat) : Nat :=
  match network.routers[i]? with
  | some r => ((r.bgpLinks[0]?).map (·.session.localAs)).getD 0
  | none => 0

def dist (i : Nat) : Nat := asDist (asOfR i)

/-- The index of `edge0_0`. -/
def e : Nat := 300

/-- The destination. -/
abbrev D : Prefix := FatTree.dst

def fineOrigB (y : Route) : Bool :=
  match y.bgp with
  | some a => a.asPath.isEmpty && a.communities == {} && !y.generated && y.nonRouting &&
      decide (0 < a.weight) && y.network == D
  | none => false

/-- The checks on one session over which router `i` (`r`) receives from `l.sender`. -/
def linkB (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  let s := l.session
  let s' := s.reverse
  match network.routers[l.sender]? with
  | none => false
  | some k =>
    s.isEbgp && s.localAs == asOfR i && s.remoteAs == asOfR l.sender &&
    (match k.config.routingPolicies.find? s'.localEnd.af.exportPolicy with
      | some pol => exportShape k.config pol
      | none => false) &&
    s'.localEnd.af.capabilities.allowRemoteAsOut == .always &&
    !s'.localEnd.af.capabilities.sendCommunity && !s'.localEnd.af.capabilities.sendExtendedCommunity &&
    !s'.additionalPaths && s'.advertiseInactive && s'.localEnd.peer.generatedRoutes.isEmpty &&
    s.localEnd.af.importPolicy.isNone && k.bgp.isSome && k.config.exportBgpFromBgpRib &&
    r.base.any (fun b => b.network == Prefix.make s.remoteIp b.network.len && !b.nonRouting) &&
    r.bgpLinks.all (fun l' => l'.session.remoteIp != s.remoteIp || l'.sender == l.sender) &&
    decide (dist i ≤ dist l.sender + 1)

/-- The checks on router `i`. -/
def routerB (i : Nat) : Bool :=
  match network.routers[i]? with
  | none => false
  | some r =>
    match r.bgp with
    | none => false
    | some p =>
      r.index == i &&
      !p.multipathEbgp && !p.multipathIbgp && p.localOriginationTypeTieBreaker == .noPreference &&
      p.aggregates.isEmpty && r.announcements.isEmpty && r.config.exportBgpFromBgpRib &&
      r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone &&
      r.externalPeers.isEmpty && !r.bgpLinks.isEmpty &&
      r.bgpLinks.all (linkB i r) &&
      decide (dist i ≤ 4) && (dist i == 0) == (i == e) &&
      (dist i == 0 || r.bgpLinks.any (fun l => dist l.sender + 1 == dist i)) &&
      r.base.all (fun b => b.network != D || i == e) &&
      -- What the router originates for the destination.
      [p.redistributionPolicy, p.independentNetworkPolicy].all (fun name =>
        match name.bind r.config.routingPolicies.find? with
        | none => true
        | some pol => r.base.all fun x => x.network != D ||
          [OriginMechanism.redistribute, .network].all fun mech =>
            match Bgp.redistribute r.config p pol mech x with
            | .ok (some y) => fineOrigB y
            | _ => true)

/-- `edge0_0` originates the destination. -/
def originB : Bool :=
  match network.routers[e]? with
  | none => false
  | some r =>
    match r.bgp with
    | none => false
    | some p =>
      match p.redistributionPolicy.bind r.config.routingPolicies.find? with
      | none => false
      | some pol => r.base.any (fun x => x.network == D && !x.nonRouting) &&
          r.base.all fun x => x.network != D || x.nonRouting ||
            match Bgp.redistribute r.config p pol .redistribute x with
            | .ok (some _) => true
            | _ => false

theorem size_eq : network.size = 500 := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem fwd_ok : network.routers.all fwdRouterB = true := by native_decide

theorem routers_ok : ∀ i : Fin 500, routerB i.val = true := by native_decide

theorem origin_ok : originB = true := by native_decide

theorem dist_e : dist e = 0 := by native_decide

theorem dist_def (i : Nat) : dist i = asDist (asOfR i) := rfl

theorem asOfR_e : asOfR e = originAs := asDist_eq_zero ((dist_def e).symm.trans dist_e)

attribute [irreducible] dist asOfR

end FatTree.Plain.K20.Proof
