import LeanBatfishLib.Lemmas.Model.Confinement

/-!
# Confinement: which prefixes a part of the network can ever hold

A method for invariants: a *region* of routers is confined to a list of network ranges when,
whatever the schedule of updates and whatever peers outside the network announce, its routers
only ever hold routes for networks in those ranges. `confined_always` proves this from a check
computed on the network (`confinementCheck`): every route a router of the region can originate
is in the ranges, OSPF only reaches it from inside the region, and each BGP session from
outside the region (or from a peer outside the network) passes routes through a policy whose
analysis (`LeanBatfish.Policy.accCall`) bounds them to the ranges.
-/

namespace LeanBatfish.Model

open Reasoning Policy Std.Do

/-- The checks on a router of the region: what it originates is known, OSPF reaches it only
from the region, and each BGP session into it passes only known routes, because the sender
is in the region or because the sender's export policy (or, for peers outside the network,
the router's import policy) bounds them. -/
def Network.routerCheck (N : Network) (region : Nat → Bool) (known : List NetRange) (r : Router) : Bool :=
  let isKnown (n : Prefix) := knownB known n
  r.isisLocal1.all (isKnown ·.network) && r.isisLocal2.all (isKnown ·.network) &&
  r.isisLinks.all (region ·.sender) &&
  r.base.all (isKnown ·.network) && r.conditionalStatics.all (isKnown ·.network) &&
  r.vrf.generatedRoutes.all (isKnown ·.network) && r.ospfLocal.all (isKnown ·.network) &&
  (match r.ospf with
    | some p => p.generatedRoutes.all (isKnown ·.network)
    | none => true) &&
  r.ospfLinks.all (region ·.sender) &&
  r.announcements.all (isKnown ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (isKnown ·.network)
    | none => true) &&
  r.externalPeers.all (fun e => match e.2.localEnd.af.importPolicy with
    | some name => policyWithin r.config name known
    | none => false) &&
  r.bgpLinks.all fun l =>
    match N.routers[l.sender]? with
    | some k =>
      (region l.sender && l.session.reverse.localEnd.peer.generatedRoutes.all (isKnown ·.network)) ||
        policyWithin k.config l.session.reverse.localEnd.af.exportPolicy known
    | none => true

/-- The region of routers selected by `region` is confined to `known` (see `confined_always`). -/
def Network.confinementCheck (N : Network) (region : Nat → Bool) (known : List NetRange) : Bool :=
  (List.range N.size).all fun i =>
    match N.routers[i]? with
    | some r => r.index == i && (!region i || N.routerCheck region known r)
    | none => true

theorem confined_empty {known : List NetRange} : Confined known {} := by
  intro r hr; simp [RouterState.routes] at hr

theorem routerKnown_of_check {N : Network} {region : Nat → Bool} {known : List NetRange}
    {r : Router} (h : N.routerCheck region known r = true) : RouterKnown known r := by
  simp only [Network.routerCheck, Bool.and_eq_true, Array.all_eq_true', knownB_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi1, hi2⟩, _⟩, hbase⟩, hstat⟩, hgen⟩, hlocal⟩, hogen⟩, _⟩, hann⟩, hagg⟩,
    hext⟩, _⟩ := h
  refine ⟨fun y hy => hbase y hy, fun y hy => hstat y hy, hgen, fun y hy => hlocal y hy,
    fun y hy => hi1 y hy, fun y hy => hi2 y hy, ?_, hann, ?_, ?_⟩
  · intro p hp g hg; rw [hp] at hogen; simp only [Array.all_eq_true', knownB_iff] at hogen
    exact hogen g hg
  · intro p hp a ha; rw [hp] at hagg; simp only [Array.all_eq_true', knownB_iff] at hagg
    exact hagg a ha
  · intro e he
    have := hext e he
    split at this
    · exact ⟨_, by assumption, this⟩
    · cases this

/-- **Confinement at any time.** If the check passes, then whatever the schedule and whatever
peers outside the network announce, every router of the region holds only routes for
networks in `known`, at every time. -/
theorem confined_always (N : Network) (region : Nat → Bool) (known : List NetRange)
    (hc : N.confinementCheck region known = true) (ψ : Theory.Schedule N.size)
    (env : N.system.Env) (t : Nat) (i : Fin N.size) (hi : region i = true) :
    Confined known (N.system.run ψ env N.init t i) := by
  refine N.system.run_invariant (fun i x => region i = true → Confined known x) N.init
    (fun _ _ => confined_empty) ?_ ψ env t i hi
  intro j Y x hY hj
  -- The states as routers read them are confined in the region.
  have hstates : ∀ k, region k = true → Confined known (N.states Y k) := by
    intro k hk
    by_cases hks : k < N.size
    · have e : N.states Y k = Y ⟨k, hks⟩ := dite_eq_left_of_eq_true (eq_true hks)
      rw [e]; exact hY _ hk
    · have e : N.states Y k = {} := dite_eq_right_of_eq_false (eq_false hks)
      rw [e]; exact confined_empty
  have hcj : N.routers[j].index = j ∧ (region j = false ∨ N.routerCheck region known N.routers[j]) := by
    have hc' : ∀ x, x < N.size → (match N.routers[x]? with
        | some r => r.index == x && (!region x || N.routerCheck region known r)
        | none => true) = true := by simpa [Network.confinementCheck] using hc
    have := hc' j j.isLt
    simp only [Array.getElem?_eq_getElem j.isLt, Bool.and_eq_true, beq_iff_eq,
      Bool.or_eq_true, Bool.not_eq_true'] at this
    exact this
  obtain ⟨hidx, hcheck⟩ := hcj
  have hcheck : N.routerCheck region known N.routers[j] = true := by
    rcases hcheck with h | h
    · rw [h] at hj; cases hj
    · exact h
  -- IPsec sessions do not hold routes: what counts is the routing update.
  show Confined known (N.routers[j].updateRoutes N.routers (N.states Y) x)
  unfold Router.updateRoutes
  split
  · rename_i st hst
    refine step_known hst (routerKnown_of_check hcheck) ?_ ?_ ?_ ?_
    · rw [hidx]; exact hstates j hj
    · intro l hl
      simp only [Network.routerCheck, Bool.and_eq_true, Array.all_eq_true'] at hcheck
      exact hstates _ (hcheck.1.1.1.1.2 l hl)
    · intro l hl
      simp only [Network.routerCheck, Bool.and_eq_true, Array.all_eq_true'] at hcheck
      exact hstates _ (hcheck.1.1.1.1.1.1.1.1.1.1.2 l hl)
    · intro l hl k hk
      simp only [Network.routerCheck, Bool.and_eq_true, Array.all_eq_true'] at hcheck
      have := hcheck.2 l hl
      rw [hk] at this
      simp only [Bool.or_eq_true, Bool.and_eq_true, Array.all_eq_true', knownB_iff] at this
      rcases this with ⟨hreg, hgen⟩ | hw
      · exact Or.inl ⟨hstates _ hreg, hgen⟩
      · exact Or.inr hw
  · rw [hidx]; exact hstates j hj

end LeanBatfish.Model
