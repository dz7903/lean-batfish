import experiments.fattree.spec.Spec
import experiments.fattree.runs.trial.Policy

/-!
# Definitions of the CB-graph proof

Distances to `edge0_0` read off the AS numbers, the invariant (best routes for the destination
carry AS paths that are walks toward `edge0_0`), the converged predicates, and the checks the
network passes, computed.
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model

/-! ## Distances -/

/-- The distance to `edge0_0` of the router with AS `a`, by the fat tree's AS numbering. -/
def dAs (a : Nat) : Nat :=
  if a = 4200000200 then 0
  else if 4200000100 ≤ a ∧ a < 4200000200 then 1
  else if 4200000200 < a ∧ a < 4200000300 then 2
  else if 4200100000 ≤ a ∧ a < 4200200000 then 2
  else if 4200001000 ≤ a ∧ a < 4200100000 then (if a % 1000 < 200 then 3 else 4)
  else 1000

section
variable (N : Network)

/-- The AS of router `i`: the local AS of its first BGP session. -/
def asOfR (i : Nat) : Nat :=
  ((N.routers[i]?).bind (·.bgpLinks[0]?)).map (·.session.localAs) |>.getD 0

/-- The distance of router `i`. -/
def distR (i : Nat) : Nat := dAs (asOfR N i)

end

/-! ## Routes for the destination -/

/-- An AS path that is a walk toward `edge0_0` from a router at distance `d`: at least `d`
segments, none a confederation segment, and the AS at position `i` at distance at most
`size - i - 1`. -/
def Walk (d : Nat) (p : AsPath) : Prop :=
  d ≤ p.size ∧ (∀ s ∈ p, s.confederation = false) ∧
    ∀ i (h : i < p.size), ∀ a ∈ p[i].asns, dAs a + i + 1 ≤ p.size

/-- A good route for the destination at a router at distance `d`. -/
def Good (d : Nat) (y : Route) : Prop :=
  ∃ attrs, y.bgp = some attrs ∧ attrs.communities = {} ∧ y.generated = false ∧ Walk d attrs.asPath

/-- A route given by redistribution: no AS path, the weight of local routes, originated here. -/
def RedistShape (y : Route) : Prop :=
  ∃ attrs, y.bgp = some attrs ∧ attrs.asPath = #[] ∧ attrs.weight = 32768 ∧
    attrs.receivedFrom = .self ∧ attrs.communities = {} ∧ y.generated = false ∧
    y.nonRouting = true

def redistShapeB (y : Route) : Bool :=
  match y.bgp with
  | some attrs => attrs.asPath.isEmpty && attrs.weight == 32768 && attrs.receivedFrom == .self &&
      attrs.communities == {} && !y.generated && y.nonRouting
  | none => false

theorem redistShape_of {y : Route} (h : redistShapeB y = true) : RedistShape y := by
  unfold redistShapeB at h
  split at h
  · rename_i attrs hb
    simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨attrs, hb, h1, h2, h3, h4, h5, h6⟩
  · cases h

/-! ## Checks -/

/-- Route `c` is a route for a prefix that contains `ip`. -/
def coversB (c : Route) (ip : Ip) : Bool := c.network == Prefix.make ip c.network.len

/-- A route the main RIB never beats: distance 0, metric 0, routing, forwarding. -/
def topB (c : Route) : Bool :=
  c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding

/-- The origination policies of a BGP process (`Router.bgpStep`). -/
def policiesOf (c : Configuration) (p : BgpProcess) : List (Option String × OriginMechanism) :=
  if c.exportBgpFromBgpRib then
    [(p.redistributionPolicy, .redistribute), (p.independentNetworkPolicy, .network)]
  else [(p.redistributionPolicy, .redistribute)]

/-- Redistributing route `x` through each origination policy succeeds, and gives no route or a
route of the shape `RedistShape`. -/
def redistOkB (c : Configuration) (p : BgpProcess) (x : Route) : Bool :=
  (policiesOf c p).all fun (name, mech) =>
    match name.bind c.routingPolicies.find? with
    | none => true
    | some pol => match Bgp.redistribute c p pol mech x with
      | .ok none => true
      | .ok (some y) => redistShapeB y
      | .error _ => false

/-- Some origination policy turns `x` into a route. -/
def redistSomeB (c : Configuration) (p : BgpProcess) (x : Route) : Bool :=
  (policiesOf c p).any fun (name, mech) =>
    match name.bind c.routingPolicies.find? with
    | none => false
    | some pol => match Bgp.redistribute c p pol mech x with
      | .ok (some _) => true
      | _ => false

/-- The checks of one session, from the receiving router `r` at index `i`. -/
def linkB (N : Network) (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  let s := l.session.reverse
  decide (l.sender < N.size) && l.session.isEbgp && l.session.localAs == asOfR N i &&
  l.session.remoteAs == asOfR N l.sender && l.session.localEnd.af.importPolicy.isNone &&
  !s.additionalPaths && s.advertiseInactive && s.localEnd.peer.generatedRoutes.isEmpty &&
  s.localEnd.af.capabilities.allowRemoteAsOut == .always &&
  !s.localEnd.af.capabilities.sendCommunity && !s.localEnd.af.capabilities.sendExtendedCommunity &&
  decide (distR N i ≤ distR N l.sender + 1) &&
  r.base.any (fun c => topB c && coversB c l.session.remoteIp) &&
  r.bgpLinks.all (fun l' => l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender) &&
  match N.routers[l.sender]? with
  | some k => k.config.exportBgpFromBgpRib && k.bgp.isSome &&
      match k.config.routingPolicies.find? s.localEnd.af.exportPolicy with
      | some pol => acceptAllShape k.config pol
      | none => false
  | none => false

/-- The checks of router `i`. -/
def routerB (N : Network) (i : Nat) : Bool :=
  match N.routers[i]? with
  | none => false
  | some r =>
    r.index == i && r.announcements.isEmpty && r.ospf.isNone && r.isis.isNone &&
    r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
    r.config.exportBgpFromBgpRib &&
    (match r.bgp with
      | some p => p.aggregates.isEmpty &&
          (Bgp.ribSettings p).localOriginationTieBreaker == .noPreference &&
          r.base.all (fun x => x.network != FatTree.dst || x.isBgpRoute ||
            (topB x && redistOkB r.config p x && distR N i == 0))
      | none => false) &&
    r.bgpLinks.all (linkB N i r)

/-- All the checks. -/
def networkB (N : Network) : Bool :=
  N.stepCheck && (List.range N.size).all (routerB N)

/-! ## The CB-graph's predicates -/

inductive Idx
  | conn
  | reach
  deriving DecidableEq, Repr, Hashable

section
variable (N : Network)

/-- The invariant of router `v`. -/
def Inv (v : Fin N.size) (x : RouterState) : Prop :=
  (∀ b ∈ x.bgpBest, b.network = FatTree.dst → Good (distR N v) b) ∧
    ∀ y ∈ x.main, y.network = FatTree.dst → y.isBgpRoute = false → y ∈ N.routers[v].base

/-- The converged predicates. -/
def Q (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, x => (∀ l ∈ N.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main)
      l.session.remoteIp = true) ∧
      ∀ c ∈ N.routers[v].base, c.network = FatTree.dst → c.isBgpRoute = false → c ∈ x.main
  | .reach, x => (∀ b ∈ x.bgpBest, b.network = FatTree.dst → b.asPath.size ≤ distR N v) ∧
      ∃ b ∈ x.bgpBest, b.network = FatTree.dst

end

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model

/-- Router `i` originates the destination: a base route for it that some origination policy
turns into a BGP route. -/
def originB (N : Network) (i : Nat) : Bool :=
  match N.routers[i]? with
  | some r => match r.bgp with
    | some p => r.base.any fun x => x.network == FatTree.dst && !x.isBgpRoute &&
        redistSomeB r.config p x
    | none => false
  | none => false

theorem origin_of {N : Network} {v : Fin N.size} (h : originB N v = true) :
    ∃ x0 ∈ N.routers[v].base, x0.network = FatTree.dst ∧ x0.isBgpRoute = false ∧
      ∃ p, N.routers[v].bgp = some p ∧ redistSomeB N.routers[v].config p x0 = true := by
  unfold originB at h
  rw [show N.routers[(v : Nat)]? = some N.routers[v] by simp] at h
  simp only [] at h
  split at h
  · rename_i p hp
    simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨x0, hx0, ⟨hn, hb⟩, hs⟩ := h
    exact ⟨x0, hx0, hn, hb, p, hp, hs⟩
  · cases h

end FatTree.Plain.K20.Proof
