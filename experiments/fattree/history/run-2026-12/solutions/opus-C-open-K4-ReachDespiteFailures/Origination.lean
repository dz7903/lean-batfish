import LeanBatfishLib
/-!
# Originated routes reach the candidates of the BGP RIB
-/
namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model

theorem foldl_net (f : Array Route → Route → Array Route)
    (h1 : ∀ acc a, ∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network)
    (h2 : ∀ acc a, ∃ y' ∈ f acc a, y'.network = a.network) :
    ∀ (l : List Route) (acc : Array Route) (z : Route),
      (z ∈ l ∨ ∃ y ∈ acc, y.network = z.network) → ∃ y ∈ l.foldl f acc, y.network = z.network
  | [], acc, z, h => by
    rcases h with h | h
    · cases h
    · exact h
  | a :: l, acc, z, h => by
    refine foldl_net f h1 h2 l (f acc a) z ?_
    rcases h with h | ⟨y, hy, hyz⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (h2 acc z)
      · exact Or.inl h
    · obtain ⟨y', hy', h'⟩ := h1 acc a y hy
      exact Or.inr ⟨y', hy', h'.trans hyz⟩

theorem set_net {acc : Array Route} {i : Nat} (hi : i < acc.size) {a : Route}
    (ha : a.network = acc[i].network) :
    ∀ y ∈ acc, ∃ y' ∈ acc.set! i a, y'.network = y.network := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  rw [Array.set!_eq_setIfInBounds]
  have hj' : j < (acc.setIfInBounds i a).size := by simpa using hj
  refine ⟨(acc.setIfInBounds i a)[j], Array.getElem_mem hj', ?_⟩
  rw [Array.getElem_setIfInBounds hj]
  split
  · subst_vars; exact ha
  · rfl

/-- `localBest` keeps a route of every prefix it is offered one for. -/
theorem localBest_net {p : BgpProcess} {rs : Array Route} {z : Route} (hz : z ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = z.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_net _ ?_ ?_ _ _ _ (Or.inl (Array.mem_toList_iff.mpr hz))
  · intro acc a y hy
    dsimp only
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      split
      · exact set_net hlt hp.1.symm y hy
      · exact ⟨y, hy, rfl⟩
  · intro acc a
    dsimp only
    split
    · exact ⟨a, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      split
      · refine ⟨a, ?_, rfl⟩
        rw [Array.set!_eq_setIfInBounds]
        have : (acc.setIfInBounds i a)[i]'(by simpa using hlt) = a := by
          rw [Array.getElem_setIfInBounds hlt]; simp
        have hm := Array.getElem_mem (xs := acc.setIfInBounds i a) (i := i) (by simpa using hlt)
        rwa [this] at hm
      · exact ⟨acc[i], Array.getElem_mem _, hp.1⟩

end FatTree.Open.K4.Proof

namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model

/-- A route a router originates from its main RIB gives a candidate of the same prefix. -/
theorem cands_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {z : Route} (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, .network)]
    else [(p.redistributionPolicy, .redistribute)]) := hnm
  obtain ⟨ws, hws⟩ := collect_each horig hnm'
  have hzw : z ∈ ws := by
    simp only [hpol] at hws
    exact collect_mem hws (x := x) (Array.mem_toList_iff.mpr hx) (zs := #[z])
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  have hzo : z ∈ originated := collect_mem horig hnm' hws hzw
  obtain ⟨y, hy, hyn⟩ := localBest_net (p := p) hzo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy) :
      y ∈ localBest p originated ++ _ ++ _)
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hyn]

end FatTree.Open.K4.Proof
