import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.AcceptAll

/-!
# The facts about a network the proof uses

Stated for any network `N` and router index `e0` (the origin of the destination), so that
they elaborate without unfolding a concrete network; `Concrete.lean` checks them for the fat
tree by evaluation.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model

section
variable (N : Network) (e0 : Nat)

def neighbors (i : Nat) : List Nat :=
  ((N.routers[i]?.map (·.bgpLinks)).getD #[]).toList.map (·.sender)

def relax (d : Array Nat) : Array Nat :=
  (Array.range N.size).map fun i =>
    if i = e0 then 0 else (neighbors N i).foldl (fun m k => min m (d.getD k 1000 + 1)) (d.getD i 1000)

def distArr : Array Nat := Nat.repeat (relax N e0) 6 (Array.replicate N.size 1000)

/-- The BGP hop distance from `e0`. -/
def dist (i : Nat) : Nat := (distArr N e0).getD i 1000

/-- The AS of router `i`. -/
def asOf (i : Nat) : Nat := ((N.routers[i]?.bind (·.bgpLinks[0]?)).map (·.session.localAs)).getD 0

def asTable : Array (Nat × Nat) := (Array.range N.size).map fun i => (asOf N i, dist N e0 i)

/-- The distance of the router of AS `a`. -/
def D (a : Nat) : Nat := (((asTable N e0).find? (·.1 == a)).map (·.2)).getD 1000

/-- The connected route of `edge0_0` for the destination. -/
def conn : Route :=
  { network := FatTree.dst, nextHop := .iface "GigabitEthernet1/0" none, protocol := .connected,
    admin := 0 }

structure LinkOK (i : Fin N.size) (l : BgpLink) : Prop where
  sender_lt : l.sender < N.size
  localAs : l.session.localAs = asOf N i
  remoteAs : l.session.remoteAs = asOf N l.sender
  tri : dist N e0 i ≤ dist N e0 l.sender + 1
  ebgp : l.session.isEbgp = true
  noAddPath : l.session.reverse.additionalPaths = false
  noGen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  noImport : l.session.localEnd.af.importPolicy = none
  advInactive : l.session.reverse.advertiseInactive = true
  acc : acceptAllB (N.routers[l.sender]!).config l.session.reverse.localEnd.af.exportPolicy = true
  mode : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  conn : ∃ r ∈ N.routers[i].base, r.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧
    r.nonRouting = false

instance (i : Fin N.size) (l : BgpLink) : Decidable (LinkOK N e0 i l) :=
  decidable_of_iff (l.sender < N.size ∧ l.session.localAs = asOf N i ∧
    l.session.remoteAs = asOf N l.sender ∧ dist N e0 i ≤ dist N e0 l.sender + 1 ∧
    l.session.isEbgp = true ∧
    l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty = true ∧
    l.session.localEnd.af.importPolicy.isNone = true ∧
    l.session.reverse.advertiseInactive = true ∧
    acceptAllB (N.routers[l.sender]!).config l.session.reverse.localEnd.af.exportPolicy = true ∧
    (match l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut with
      | .always => true | _ => false) = true ∧
    N.routers[i].base.any (fun r => r.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ &&
      !r.nonRouting) = true) (by
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      refine ⟨h1, h2, h3, h4, h5, h6, by simpa using h7, by simpa using h8, h9, h10, ?_, ?_⟩
      · split at h11 <;> simp_all
      · obtain ⟨r, hr, hr2⟩ := Array.any_eq_true'.mp h12
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hr2
        exact ⟨r, hr, hr2⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨r, hr, hr1, hr2⟩⟩
      refine ⟨h1, h2, h3, h4, h5, h6, by simp [h7], by simp [h8], h9, h10, by rw [h11], ?_⟩
      exact Array.any_eq_true'.mpr ⟨r, hr, by simp [hr1, hr2]⟩)

/-- What holds of every router. -/
structure RouterOK (i : Fin N.size) : Prop where
  index : N.routers[i].index = i.val
  exportFromRib : N.routers[i].config.exportBgpFromBgpRib = true
  ospf : N.routers[i].ospf = none
  isis : N.routers[i].isis = none
  statics : N.routers[i].conditionalStatics = #[]
  gens : N.routers[i].vrf.generatedRoutes = #[]
  announcements : N.routers[i].announcements = #[]
  externalPeers : N.routers[i].externalPeers = #[]
  bgp : ∃ p, N.routers[i].bgp = some p ∧ p.aggregates = #[] ∧ p.multipathEbgp = false ∧
    p.multipathIbgp = false
  base : ∀ r ∈ N.routers[i].base, r.nonForwarding = false ∧
    (r.network = FatTree.dst → i.val = e0 ∧ r = conn)

instance (i : Fin N.size) : Decidable (RouterOK N e0 i) :=
  decidable_of_iff (N.routers[i].index = i.val ∧ N.routers[i].config.exportBgpFromBgpRib = true ∧
    N.routers[i].ospf.isNone = true ∧ N.routers[i].isis.isNone = true ∧
    N.routers[i].conditionalStatics.isEmpty = true ∧ N.routers[i].vrf.generatedRoutes.isEmpty = true ∧
    N.routers[i].announcements.isEmpty = true ∧ N.routers[i].externalPeers.isEmpty = true ∧
    (match N.routers[i].bgp with
      | some p => p.aggregates.isEmpty && !p.multipathEbgp && !p.multipathIbgp
      | none => false) = true ∧
    ∀ r ∈ N.routers[i].base, r.nonForwarding = false ∧
      (r.network = FatTree.dst → i.val = e0 ∧ r = conn)) (by
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      refine ⟨h1, h2, by simpa using h3, by simpa using h4, by simpa using h5, by simpa using h6,
        by simpa using h7, by simpa using h8, ?_, h10⟩
      split at h9
      · rename_i p hp; simp at h9; exact ⟨p, hp, by simpa using h9.1.1, h9.1.2, h9.2⟩
      · simp at h9
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨p, hp, h9, h9', h9''⟩, h10⟩
      refine ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl, by rw [h5]; rfl, by rw [h6]; rfl,
        by rw [h7]; rfl, by rw [h8]; rfl, ?_, h10⟩
      show (match N.routers[i].bgp with
        | some p => p.aggregates.isEmpty && !p.multipathEbgp && !p.multipathIbgp
        | none => false) = true
      rw [hp]; simp [h9, h9', h9''])

/-- What `e0` originates for the destination: the redistribution of its connected route. -/
structure OriginOK (own : Route) : Prop where
  lt : e0 < N.size
  conn_mem : conn ∈ (N.routers[e0]!).base
  network : own.network = FatTree.dst
  asPath : own.asPath = #[]
  generated : own.generated = false
  bgpSome : own.bgp.isSome = true
  comms : (own.bgp.getD {}).communities = {}
  nonRouting : own.nonRouting = true
  /-- Every origination policy gives `own` or nothing from the connected route, and the
  redistribution policy gives `own`. -/
  redist : ∃ p, (N.routers[e0]!).bgp = some p ∧
    (∀ name mech, (name, mech) ∈ [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, .network)] → ∀ pol,
      name.bind (N.routers[e0]!).config.routingPolicies.find? = some pol →
      Bgp.redistribute (N.routers[e0]!).config p pol mech conn = .ok (some own) ∨
      Bgp.redistribute (N.routers[e0]!).config p pol mech conn = .ok none) ∧
    ∃ pol, p.redistributionPolicy.bind (N.routers[e0]!).config.routingPolicies.find? = some pol ∧
      Bgp.redistribute (N.routers[e0]!).config p pol .redistribute conn = .ok (some own)

end

end Trial
