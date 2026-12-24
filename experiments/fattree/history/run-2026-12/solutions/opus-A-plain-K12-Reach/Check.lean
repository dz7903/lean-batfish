import experiments.fattree.runs.trial.Step

/-!
# `Hyp` from checks that evaluate
-/

namespace Trial

open LeanBatfish LeanBatfish.Model

section
variable (N : Network) (e0 : Nat)

/-- The route the origin's redistribution policy makes of its connected route. -/
def ownOf : Route :=
  match (N.routers[e0]!).bgp with
  | some p => match p.redistributionPolicy.bind (N.routers[e0]!).config.routingPolicies.find? with
    | some pol => match Bgp.redistribute (N.routers[e0]!).config p pol .redistribute conn with
      | .ok (some r) => r
      | _ => default
    | none => default
  | none => default

def redistB (own : Route) : Bool :=
  match (N.routers[e0]!).bgp with
  | some p =>
    [(p.redistributionPolicy, OriginMechanism.redistribute),
      (p.independentNetworkPolicy, OriginMechanism.network)].all (fun (name, mech) =>
      match name.bind (N.routers[e0]!).config.routingPolicies.find? with
      | some pol => match Bgp.redistribute (N.routers[e0]!).config p pol mech conn with
        | .ok (some r) => r == own
        | .ok none => true
        | .error _ => false
      | none => true) &&
    (match p.redistributionPolicy.bind (N.routers[e0]!).config.routingPolicies.find? with
      | some pol => match Bgp.redistribute (N.routers[e0]!).config p pol .redistribute conn with
        | .ok (some r) => r == own
        | _ => false
      | none => false)
  | none => false

theorem redist_of (own : Route) (h : redistB N e0 own = true) : ∃ p, (N.routers[e0]!).bgp = some p ∧
    (∀ name mech, (name, mech) ∈ [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, .network)] → ∀ pol,
      name.bind (N.routers[e0]!).config.routingPolicies.find? = some pol →
      Bgp.redistribute (N.routers[e0]!).config p pol mech conn = .ok (some own) ∨
      Bgp.redistribute (N.routers[e0]!).config p pol mech conn = .ok none) ∧
    ∃ pol, p.redistributionPolicy.bind (N.routers[e0]!).config.routingPolicies.find? = some pol ∧
      Bgp.redistribute (N.routers[e0]!).config p pol .redistribute conn = .ok (some own) := by
  unfold redistB at h
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨p, hp, ?_, ?_⟩
    · intro name mech hm pol hpol
      have := h1 (name, mech) hm
      simp only [hpol] at this
      split at this
      · rename_i r hr; left; rw [hr]; simp at this; rw [this]
      · rename_i hr; right; exact hr
      · simp at this
    · split at h2
      · rename_i pol hpol
        refine ⟨pol, hpol, ?_⟩
        split at h2
        · rename_i r hr; rw [hr]; simp at h2; rw [h2]
        · simp at h2
      · simp at h2
  · simp at h

def AllLinks : Prop := ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, LinkOK N e0 i l
def AllRouters : Prop := ∀ i : Fin N.size, RouterOK N e0 i
def Near : Prop := ∀ i : Fin N.size, i.val ≠ e0 →
    ∃ l ∈ N.routers[i].bgpLinks, dist N e0 l.sender + 1 = dist N e0 i
def DistOK : Prop := dist N e0 e0 = 0 ∧ ∀ i : Fin N.size, dist N e0 i ≤ 4 ∧
    (dist N e0 i = 0 → i.val = e0) ∧ D N e0 (asOf N i) = dist N e0 i
def DZero : Prop := ∀ e ∈ asTable N e0, e.2 = 0 → e.1 = asOf N e0
def IpInj : Prop := ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, ∀ l' ∈ N.routers[i].bgpLinks,
    l.session.remoteIp = l'.session.remoteIp → l.sender = l'.sender
def OwnOK (own : Route) : Prop :=
  e0 < N.size ∧ conn ∈ (N.routers[e0]!).base ∧ own.network = FatTree.dst ∧ own.asPath = #[] ∧
    own.generated = false ∧ own.bgp.isSome = true ∧ (own.bgp.getD {}).communities = {} ∧
    own.nonRouting = true ∧ redistB N e0 own = true

instance : Decidable (AllLinks N e0) := by unfold AllLinks; infer_instance
instance : Decidable (AllRouters N e0) := by unfold AllRouters; infer_instance
instance : Decidable (Near N e0) := by unfold Near; infer_instance
instance : Decidable (DistOK N e0) := by unfold DistOK; infer_instance
instance : Decidable (DZero N e0) := by unfold DZero; infer_instance
instance : Decidable (IpInj N) := by unfold IpInj; infer_instance
instance (own : Route) : Decidable (OwnOK N e0 own) := by unfold OwnOK; infer_instance

theorem hyp_of (own : Route) (h1 : AllLinks N e0) (h2 : AllRouters N e0) (h3 : Near N e0)
    (h4 : DistOK N e0) (h5 : DZero N e0) (h6 : IpInj N) (h7 : OwnOK N e0 own)
    (h8 : N.stepCheck = true) : Hyp N e0 own where
  links := h1
  routers := h2
  near := h3
  dist_le i := (h4.2 i).1
  dist_e0 := h4.1
  dist_zero i := (h4.2 i).2.1
  D_as i := (h4.2 i).2.2
  D_zero := h5
  ipInj := h6
  origin := ⟨h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1, h7.2.2.2.2.1, h7.2.2.2.2.2.1, h7.2.2.2.2.2.2.1,
    h7.2.2.2.2.2.2.2.1, redist_of N e0 own h7.2.2.2.2.2.2.2.2⟩
  stepCheck := h8

end

end Trial
