import experiments.fattree.runs.trial.Step

/-!
# The facts, from the boolean check
-/

namespace FatTree.VF

open LeanBatfish LeanBatfish.Model

variable {N : Network} {o : Nat} {D : Array Nat}

theorem allDistinct_pairwise {l : List Nat} (h : allDistinct l = true) : l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.Pairwise.cons ?_ (ih h.2)
    intro b hb hab
    subst hab
    have := List.contains_iff_mem.mpr hb
    rw [this] at h
    cases h.1

theorem inj_of (h : asnInjB N = true) :
    ∀ u v, u < N.size → v < N.size → asn N u = asn N v → u = v := by
  have hp := allDistinct_pairwise h
  rw [List.pairwise_map] at hp
  intro u v hu hv he
  rcases Nat.lt_trichotomy u v with huv | huv | huv
  · have := List.pairwise_iff_getElem.mp hp u v (by simpa using hu) (by simpa using hv) huv
    simp at this; exact absurd he this
  · exact huv
  · have := List.pairwise_iff_getElem.mp hp v u (by simpa using hv) (by simpa using hu) huv
    simp at this; exact absurd he.symm this

theorem routerFacts_of {i : Nat} (h : routerB N o D i = true) :
    RouterFacts N o D i ∧ ∀ l ∈ (rt N i).bgpLinks, LinkFacts N o D i l := by
  unfold routerB at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Array.all_eq_true', Array.any_eq_true', Bool.or_eq_true, decide_eq_true_eq,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩ := h
  have hl : ∀ l ∈ (rt N i).bgpLinks, LinkFacts N o D i l := fun l hl => linkFacts (h11 l hl)
  obtain ⟨t, ht⟩ := h15
  have htn : tierN N i = t := by simp [tierN, ht]
  refine ⟨⟨h1, ?_, h3, h4, h5, h6, h7, ?_, ?_, ?_, ?_, h14, ?_, ?_⟩, hl⟩
  · split at h2
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h2
      exact ⟨p, hp, h2.1.1, h2.1.2, h2.2⟩
    · cases h2
  · intro z hz
    have := h9 z hz
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this
  · intro hne z hz
    rcases h10 with h | h
    · exact absurd h hne
    · have := h z hz
      simpa using this
  · intro l hl l2 hl2 heq
    have := h12 l hl l2 hl2
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd heq h
    · exact h
  · intro hne
    rcases h13 with h | h
    · exact absurd h hne
    · obtain ⟨l, hl, hd⟩ := h
      exact ⟨l, hl, hd⟩
  · rw [htn, h16, ht]
  · rw [htn, ht]

theorem origFacts_of (h : originB N o D = true) :
    o < N.size ∧ dist D o = 0 ∧ up N o o = true ∧ OrigFacts N o := by
  unfold originB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Array.any_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, ⟨?_, ?_, ?_⟩⟩
  · intro y hy
    have := h4 y hy
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff,
      Option.isSome_iff_exists] at this
    obtain ⟨⟨⟨⟨⟨hp, hnr⟩, ⟨a, ha⟩⟩, hg⟩, hna⟩, hne⟩ := this
    refine ⟨hp, hnr, hg, a, ha, ?_, ?_⟩
    · simpa [Route.communities, ha] using hna
    · simpa [Route.communities, ha] using hne
  · obtain ⟨z, hz, hzp⟩ := h5
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hzp
    exact ⟨z, hz, hzp⟩
  · obtain ⟨z, hz, hzp⟩ := h5
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hzp
    split at h6
    · rename_i p hp
      refine ⟨p, hp, ?_⟩
      have hz6 := Array.all_eq_true'.mp h6 z hz
      simp only [hzp.1, bne_self_eq_false, Bool.false_or] at hz6
      split at hz6
      · rename_i pol hpol
        refine ⟨pol, hpol, fun x hx hxd => ?_⟩
        have hx6 := Array.all_eq_true'.mp h6 x hx
        simp only [hxd, bne_self_eq_false, Bool.false_or, hpol] at hx6
        split at hx6
        · rename_i y hy
          exact ⟨y, hy, by simpa using hx6⟩
        · cases hx6
      · cases hz6
    · cases h6

theorem facts_of (h : checkWith N o D = true) : Facts N o D := by
  unfold checkWith at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hs, ho⟩, hi⟩, hr⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := origFacts_of ho
  exact ⟨fun i hi l hl => (routerFacts_of (hr i hi)).2 l hl, h2, h3, h1, inj_of hi, hs,
    fun i hi => (routerFacts_of (hr i hi)).1, h4⟩

theorem eventually_of_check (h : check N = true) :
    ∃ o D, Facts N o D := ⟨_, _, facts_of h⟩

end FatTree.VF
