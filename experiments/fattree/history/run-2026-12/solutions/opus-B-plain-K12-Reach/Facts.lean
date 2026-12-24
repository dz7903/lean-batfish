import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Lemmas

/-!
# Facts about the 12-pod fat tree under `plain`, computed

Distances from `edge0_0` (hop counts over the BGP sessions), and the facts about the
configurations that the proof uses, each checked by `native_decide`.
-/

namespace FatTree.Plain.K12.Proof

open LeanBatfish LeanBatfish.Model

set_option maxRecDepth 100000

/-- The index of `edge0_0`, which originates the destination. -/
def originIdx : Nat := 108

/-- One round of Bellman-Ford over the BGP sessions. -/
def relax (net : Array Router) (d : Array Nat) : Array Nat :=
  net.mapIdx fun i r => r.bgpLinks.foldl (fun m l => min m (d.getD l.sender 1000 + 1)) (d.getD i 1000)

/-- Hop distances from `edge0_0` (1000: unreachable). -/
def distArr : Array Nat :=
  (List.range 10).foldl (fun d _ => relax network.routers d)
    ((Array.replicate network.size 1000).set! originIdx 0)

def dist (i : Nat) : Nat := distArr.getD i 1000

/-- The AS of router `i`. -/
def asOf (i : Nat) : Nat := ((network.routers.getD i default).bgpLinks.getD 0 default).session.localAs

def asTable : List (Nat × Nat) := (List.range network.size).map fun i => (asOf i, dist i)

/-- The distance of the router with AS `a`. -/
def asDist (a : Nat) : Nat :=
  match asTable.find? (·.1 == a) with
  | some (_, d) => d
  | none => 1000

def originAs : Nat := 4200000200

/-- The connected route of the destination at `edge0_0`. -/
def r0 : Route := ((network.routers.getD originIdx default).base.filter (·.network == FatTree.dst)).getD 0 default

/-- Its redistribution into BGP. -/
def y0 : Route :=
  let r := network.routers.getD originIdx default
  match r.bgp with
  | some p => match p.redistributionPolicy.bind r.config.routingPolicies.find? with
    | some pol => match Bgp.redistribute r.config p pol .redistribute r0 with
      | .ok (some y) => y
      | _ => default
    | none => default
  | none => default

/-- The shape of the export policy Batfish generates for a neighbor without a route map. -/
def isPeerExport (p : RoutingPolicy) : Option String :=
  match p.statements.toList with
  | [.ifThen (.call c) ts fs] =>
    match ts.toList, fs.toList with
    | [.static .exitAccept], [.static .exitReject] => some c
    | _, _ => none
  | _ => none

def isReturnTrue (p : RoutingPolicy) : Bool :=
  match p.statements.toList with
  | [.static .returnTrue] => true
  | _ => false

theorem isPeerExport_eq {p : RoutingPolicy} {c : String} (h : isPeerExport p = some c) :
    p = peerExport p.name c := by
  obtain ⟨name, ⟨stmts⟩⟩ := p
  simp only [isPeerExport] at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      rename_i ts fs _ _ h1 h2
      obtain ⟨tl⟩ := ts
      obtain ⟨fl⟩ := fs
      simp only at h1 h2
      subst h1 h2
      rfl
    · cases h
  · cases h

theorem isReturnTrue_eq {p : RoutingPolicy} (h : isReturnTrue p = true) :
    p.statements = #[.static .returnTrue] := by
  obtain ⟨name, ⟨stmts⟩⟩ := p
  unfold isReturnTrue at h
  split at h
  · rename_i hs; simp only at hs; simp [hs]
  · cases h

/-- The export policy of `k` over session `s` is `peerExport` calling a policy that accepts. -/
def exportOk (k : Router) (s : Bgp.Session) : Bool :=
  match k.config.routingPolicies.find? s.localEnd.af.exportPolicy with
  | some pol => match isPeerExport pol with
    | some c => match k.config.routingPolicies.find? c with
      | some cp => isReturnTrue cp
      | none => false
    | none => false
  | none => false

/-- The checks on one router. -/
def routerCheck (i : Nat) (r : Router) : Bool :=
  r.index == i && r.config.exportBgpFromBgpRib && r.announcements.isEmpty && r.ospf.isNone &&
  r.isis.isNone && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath &&
      (Bgp.ribSettings p).localOriginationTieBreaker == .noPreference &&
      p.independentNetworkPolicy.isNone
    | none => false) &&
  (if i == originIdx then r.base.all (fun c => c.network != FatTree.dst || c == r0)
    else r.base.all (·.network != FatTree.dst)) &&
  dist i < 1000 && (i == originIdx || 0 < dist i)

/-- The checks on one session, `l`, of router `i`. -/
def linkCheck (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  let s := l.session
  l.sender < network.size && l.sender != i && s.isEbgp && s.localEnd.af.importPolicy.isNone &&
  !s.remoteEnd.af.capabilities.sendCommunity && !s.remoteEnd.af.capabilities.sendExtendedCommunity &&
  s.remoteEnd.af.capabilities.allowRemoteAsOut == .always &&
  s.reverse.advertiseInactive && !s.reverse.additionalPaths &&
  s.reverse.localEnd.peer.generatedRoutes.isEmpty &&
  exportOk (network.routers.getD l.sender default) s.reverse &&
  dist i ≤ dist l.sender + 1 && asDist s.remoteAs ≤ dist l.sender && asDist s.localAs == dist i &&
  r.base.any (fun c => !c.nonRouting && c.network == Prefix.make s.remoteIp ⟨31, by decide⟩) &&
  r.bgpLinks.all (fun l2 => l2.session.remoteIp != s.remoteIp || l2.sender == l.sender)

theorem size_eq : network.size = 180 := by native_decide

def allRouters (N : Network) : Bool :=
  (List.finRange N.size).all fun i => routerCheck i.val N.routers[i]

def allLinks (N : Network) : Bool :=
  (List.finRange N.size).all fun i => N.routers[i].bgpLinks.all fun l => linkCheck i.val N.routers[i] l

theorem allRouters_ok : allRouters network = true := by native_decide

theorem allLinks_ok : allLinks network = true := by native_decide

theorem routers_of {N : Network} (h : allRouters N = true) (i : Fin N.size) :
    routerCheck i.val N.routers[i] = true := by
  simp only [allRouters, List.all_eq_true] at h
  exact h i (List.mem_finRange i)

theorem links_of {N : Network} (h : allLinks N = true) (i : Fin N.size) :
    ∀ l ∈ N.routers[i].bgpLinks, linkCheck i.val N.routers[i] l = true := by
  simp only [allLinks, List.all_eq_true, Array.all_eq_true'] at h
  exact h i (List.mem_finRange i)

theorem asTable_origin : asTable.all (fun e => e.2 != 0 || e.1 == originAs) = true := by
  native_decide

theorem dist_origin : dist originIdx = 0 := by native_decide

theorem step_check : network.stepCheck = true := by native_decide

theorem fwd_check : network.routers.all fwdRouterB = true := by native_decide

set_option maxRecDepth 100000 in
theorem r0_facts : r0.network = FatTree.dst ∧ r0.bgp = none ∧ r0.nonRouting = false ∧
    r0.admin = 0 ∧ r0.metric = 0 ∧ r0 ∈ (network.routers.getD originIdx default).base := by
  native_decide

set_option maxRecDepth 100000 in
theorem y0_facts : y0.network = FatTree.dst ∧ y0.asPath = #[] ∧ y0.bgp.isSome = true ∧
    y0.communities = {} ∧ y0.nonRouting = true ∧ y0.generated = false := by
  native_decide

set_option maxRecDepth 100000 in
theorem y0_redistribute : ∀ p pol, (network.routers.getD originIdx default).bgp = some p →
    p.redistributionPolicy.bind (network.routers.getD originIdx default).config.routingPolicies.find? = some pol →
    Bgp.redistribute (network.routers.getD originIdx default).config p pol .redistribute r0 = .ok (some y0) := by
  intro p pol hp hpol
  have : (match (network.routers.getD originIdx default).bgp with
    | some p => match p.redistributionPolicy.bind (network.routers.getD originIdx default).config.routingPolicies.find? with
      | some pol => match Bgp.redistribute (network.routers.getD originIdx default).config p pol .redistribute r0 with
        | .ok (some y) => decide (y = y0)
        | _ => false
      | none => false
    | none => false) = true := by native_decide
  rw [hp] at this
  simp only [hpol] at this
  split at this
  · rename_i y hy; simp at this; rw [hy, this]
  · cases this

end FatTree.Plain.K12.Proof

namespace FatTree.Plain.K12.Proof
open LeanBatfish LeanBatfish.Model

theorem origin_pol : (match (network.routers.getD originIdx default).bgp with
    | some p => (p.redistributionPolicy.bind
        (network.routers.getD originIdx default).config.routingPolicies.find?).isSome
    | none => false) = true := by
  native_decide

end FatTree.Plain.K12.Proof
