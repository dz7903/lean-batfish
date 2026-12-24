import experiments.fattree.runs.trial.Cands

/-! The invariant: every BGP route for the destination is a walk route. -/

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

attribute [local irreducible] oIdx network

/-- `js` is a walk from `k` along BGP sessions (each router to a router it receives from),
ending at `edge0_0`. -/
def Walk : Nat → List Nat → Prop
  | k, [] => k = oIdx
  | k, j :: js => (∃ l ∈ (network.routers[k]!).bgpLinks, l.sender = j) ∧ Walk j js

/-- The AS path of a list of routers. -/
def pathL (js : List Nat) : AsPath := (js.map fun j => AsSet.single (asNum j)).toArray

/-- A route router `i` learned over one of its sessions, along a walk to `edge0_0`. -/
def LGood (i : Nat) (r : Route) : Prop :=
  ∃ a, Shaped r a ∧ a.originMechanism = .learned ∧ ∃ l ∈ (network.routers[i]!).bgpLinks, ∃ js,
    a.receivedFrom = .ip l.session.remoteIp ∧ Walk l.sender js ∧ a.asPath = pathL (l.sender :: js)

def Good (i : Nat) (r : Route) : Prop := if i = oIdx then r ∈ origRoutes else LGood i r

def Inv (i : Nat) (x : RouterState) : Prop :=
  AllFwd x ∧ (∀ y ∈ x.bgp, y.network = dst → Good i y) ∧
  (∀ y ∈ x.bgpBest, y.network = dst → Good i y) ∧
  (∀ y ∈ x.main, y.network = dst →
    if i = oIdx then y ∈ (network.routers[i]!).base else y ∈ x.bgpBest)

theorem inv_empty (i : Nat) : Inv i {} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy; simp [RouterState.routes] at hy
  all_goals intro y hy; simp at hy

theorem origOk_of {z : Route} (hz : z ∈ origRoutes) : origOk z = true := by
  have h := origOk_all
  simp only [Array.all_eq_true'] at h
  exact h z hz

theorem pathL_cons (j : Nat) (js : List Nat) :
    pathL (j :: js) = #[AsSet.single (asNum j)] ++ pathL js := by
  simp [pathL]

theorem walk_contains : ∀ (k : Nat) (js : List Nat), Walk k js →
    Bgp.AsPath.containsAs (pathL (k :: js)) (asNum oIdx) = true := by
  intro k js
  induction js generalizing k with
  | nil =>
    intro h
    simp only [Walk] at h
    subst h
    simp [pathL, Bgp.AsPath.containsAs, Bgp.AsSet.contains, AsSet.single]
  | cons j js ih =>
    intro h
    have := ih j h.2
    rw [pathL_cons]
    simp only [Bgp.AsPath.containsAs, Array.any_append] at this ⊢
    simp [this]

theorem origRoutes_facts {z : Route} (hz : z ∈ origRoutes) :
    ∃ a, z.bgp = some a ∧ a.asPath = #[] ∧ a.communities = {} ∧ z.nonRouting = true ∧
      z.generated = false ∧ z.network = dst := by
  have h := origOk_of hz
  simp only [origOk, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hn, hp⟩, ⟨a, ha⟩⟩, hc⟩, hnr⟩, hg⟩ := h
  refine ⟨a, ha, ?_, ?_, hnr, hg, hn⟩
  · simpa [Route.asPath, ha] using hp
  · simpa [Route.communities, ha] using hc

theorem isBgp_of_good {i : Nat} {r : Route} (h : Good i r) : r.isBgpRoute = true := by
  unfold Good at h
  split at h
  · obtain ⟨a, ha, _, _, _, hg, _⟩ := origRoutes_facts h
    simp [Route.isBgpRoute, ha, hg]
  · obtain ⟨a, hs, _⟩ := h
    simp [Route.isBgpRoute, hs.bgp, hs.gen]

theorem states_eq (Y : Fin network.size → RouterState) {k : Nat} (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

/-- The facts of `oCheckR`. -/
theorem oFactsR {r : Router} (h : oCheckR r = true) : ∃ p pol, r.bgp = some p ∧
    p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol ∧
    (∃ y ∈ r.base, y.network = dst) ∧
    ∀ y ∈ r.base, y.network = dst →
      y.bgp = none ∧ y.nonRouting = false ∧
      ∃ z, Bgp.redistribute r.config p pol .redistribute y = .ok (some z) := by
  unfold oCheckR at h
  split at h
  · cases h
  rename_i p hp
  split at h
  · cases h
  rename_i pol hpol
  simp only [Bool.and_eq_true, Array.any_eq_true', beq_iff_eq, Array.all_eq_true'] at h
  refine ⟨p, pol, hp, hpol, h.1, fun y hy hd => ?_⟩
  have := h.2 y (Array.mem_filter.mpr ⟨hy, by simp [hd]⟩)
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
  obtain ⟨⟨hb, hnr⟩, hz⟩ := this
  refine ⟨hb, hnr, ?_⟩
  split at hz
  · exact ⟨_, ‹_›⟩
  · cases hz

theorem mem_origOf {r : Router} {p : BgpProcess} {pol : RoutingPolicy} (hp : r.bgp = some p)
    (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol)
    {y z : Route} (hy : y ∈ r.base) (hd : y.network = dst)
    (hz : Bgp.redistribute r.config p pol .redistribute y = .ok (some z)) : z ∈ origOf r := by
  unfold origOf
  simp only [hp, hpol]
  refine Array.mem_filterMap.mpr ⟨y, Array.mem_filter.mpr ⟨hy, by simp [hd]⟩, ?_⟩
  rw [hz]

/-- The router `edge0_0`. -/
abbrev oR : Router := network.routers[oIdx]'oIdx_lt

theorem origRoutes_eq : origRoutes = origOf oR := by
  unfold origRoutes; rw [getElem!_eq oIdx_lt]

theorem o_check : oCheckR oR = true := by
  show oCheckR (network.routers[oIdx]'oIdx_lt) = true
  rw [← getElem!_eq oIdx_lt]; exact oCheck_true

end FatTree.Plain.K40.Proof
