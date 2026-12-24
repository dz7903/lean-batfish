import experiments.fattree.runs.trial.Links

/-!
# Verification conditions at `edge0_0` and of the selection, by the solver

* `orig_fits`, `orig_some`: what `edge0_0` originates for the destination from its main RIB
  is a BGP route with an empty path, and its connected route gives one.
* `dom_ok`: among learned routes with weight 0 and local preference 100 at least `d` long, a
  route exactly `d` long beats a longer one.
-/

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

set_option maxHeartbeats 0 in
theorem orig_some (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (configAt snapshot 1200).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hb : x.bgp = none) (hg : x.generated = false) (hp : x.protocol = .connected)
    (hn : x.network = dst) :
    Triple (Bgp.redistribute (configAt snapshot 1200) p pol .redistribute x) True
      (fun o => ∃ y, o = some y ∧ y.network = dst ∧ PreOf 0 y) (fun _ => False) := by
  simp only [configAt, reduceClosed, Option.some.injEq] at hpol
  subst hpol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, xb, _, _, _, _⟩ := x
  simp only at hb hg hp hn
  subst hb hg hp hn
  route_vc [Bgp.redistribute, Bgp.fromMainRib, preOf0, noStop_def, Option.isSome_none, Bool.false_eq_true]

set_option maxHeartbeats 0 in
theorem orig_fits (p : BgpProcess)
    (h1 : p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~")
    (h2 : p.independentNetworkPolicy = none) (name : Option String) (mech : OriginMechanism)
    (hm : (name, mech) ∈ bgpOrigination (configAt snapshot 1200) p) (pol : RoutingPolicy)
    (hpol : name.bind (configAt snapshot 1200).routingPolicies.find? = some pol)
    (x : Route) (hx : Iface 0 x) (hn : x.network = dst) :
    Triple (Bgp.redistribute (configAt snapshot 1200) p pol mech x) True
      (fun o => ∀ y, o = some y → PreOf 0 y) (fun _ => True) := by
  simp only [bgpOrigination, h1, h2, configAt, reduceClosed, List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false, ↓reduceIte] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [configAt, reduceClosed, Option.bind, Option.some.injEq] at hpol
    subst hpol
    rw [iface0] at hx
    cases hxb : x.bgp with
    | some a =>
      have : x.isBgpRoute = true := by simp [Route.isBgpRoute, hxb, hx.1]
      rw [redistribute_bgpRoute this]
      apply Triple.iff.mpr
      intro _
      show ∀ z, none = some z → PreOf 0 z
      intro z hz
      cases hz
    | none =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, xb, _, _, _, _⟩ := x
      simp only at hx hn hxb
      subst hn hxb
      route_vc [Bgp.redistribute, Bgp.fromMainRib, preOf0, noStop_def, Option.isSome_none, Bool.false_eq_true]
  · simp at hpol

/-- What a router's candidates are, for the selection: learned eBGP routes with weight 0 and
local preference 100, at least `d` long. -/
def Cand (d : Nat) (r : Route) : Prop :=
  r.protocol = .bgp ∧ ∃ a, r.bgp = some a ∧ a.weight = 0 ∧ a.localPreference = 100 ∧
    a.originMechanism = .learned ∧ d ≤ a.asPath.length

/-- A BGP route exactly `d` long. -/
def ShortE (d : Nat) (r : Route) : Prop := ∃ a, r.bgp = some a ∧ a.asPath.length = d

theorem dom_ok (d : Nat) : Dominates (Cand d) (ShortE d) := by
  dominates_vc [Cand, ShortE]

end FatTree.Plain.K40.Sol
