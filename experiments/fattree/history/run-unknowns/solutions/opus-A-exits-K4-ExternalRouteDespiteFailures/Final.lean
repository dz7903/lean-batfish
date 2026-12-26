import experiments.fattree.runs.trial.Main
import experiments.fattree.runs.trial.Paths

/-!
# Assembly
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem le_foldr_max {α : Type} (f : α → Nat) :
    ∀ (l : List α), ∀ a ∈ l, f a ≤ l.foldr (fun x acc => max (f x) acc) 0 := by
  intro l
  induction l with
  | nil => intro a h; cases h
  | cons x xs ih =>
    intro a h
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih a h) (Nat.le_max_right _ _)

/-- Finitely many eventual properties hold together from some time on. -/
theorem eventually_all {n : Nat} {P : Fin n → Prop} {Q : Fin n → Nat → Prop}
    (h : ∀ i, P i → ∃ T, ∀ t, T ≤ t → Q i t) : ∃ T, ∀ i, P i → ∀ t, T ≤ t → Q i t := by
  classical
  let Tf : Fin n → Nat := fun i => if hi : P i then Classical.choose (h i hi) else 0
  refine ⟨(List.finRange n).foldr (fun x acc => max (Tf x) acc) 0, fun i hi t ht => ?_⟩
  have h1 : Tf i ≤ _ := le_foldr_max Tf _ i (List.mem_finRange i)
  have h2 : Tf i = Classical.choose (h i hi) := by simp [Tf, hi]
  exact Classical.choose_spec (h i hi) t (by omega)

theorem tier_edge {i : Fin network.size} (h : IsEdge network i) : tierOf i = 0 := by
  unfold tierOf; unfold IsEdge at h; rw [h]; rfl

theorem not_self_failed {F : List (Fin network.size × Fin network.size)}
    (hF : ∀ l ∈ F, Link network l.1 l.2) (i : Fin network.size) : (i, i) ∉ bothWays network F := by
  intro h
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨⟨u, v⟩, hf, h⟩ := h
  have huv : u = v := by
    rcases h with h | h <;> simp only [Prod.mk.injEq] at h
    · rw [← h.1, ← h.2]
    · rw [← h.1, ← h.2]
  subst huv
  obtain ⟨l, hl, hs⟩ := hF _ hf
  exact (linkFacts u hl).2.ne hs

theorem main_theorem (p : Prefix) (hp : External p) (S : List Nat) (hS : S ∈ allS)
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) := by
  intro ψ hψ env henv
  obtain ⟨hlive, hfresh⟩ := hψ
  have hself : ∀ i, ψ.Fresh i i := fun i => hfresh i i (not_self_failed hF i)
  have hedge : ∀ e, IsEdge network e → ∃ T, ∀ t, T ≤ t →
      ∃ r ∈ (network.system.run ψ env network.init t e).bgpBest, r.network = p := by
    intro e he
    obtain ⟨a, c, hq, hcW, hae, hca⟩ := path_exists hS F W hk e (tier_edge he)
    obtain ⟨⟨la, hla, hka, rfl, a0, hopa⟩, ⟨lc, hlc, hkc, rfl, c0, hopc⟩, hct⟩ := mem_paths hq
    have hc := core_eventually hp hS hlive henv ⟨lc.sender, hkc⟩ hct hcW (hself _)
    have ha := link_eventually hp hS hlive henv ⟨la.sender, hka⟩ hlc hkc hopc (hself _)
      (hfresh _ _ hca) hc
    exact link_eventually hp hS hlive henv e hla hka hopa (hself _) (hfresh _ _ hae) ha
  obtain ⟨T, hT⟩ := eventually_all hedge
  refine ⟨T, fun t ht => ⟨fun i hi => ?_, fun i r hsel => ?_⟩⟩
  · obtain ⟨r, hr, hrp⟩ := hT i hi t ht
    exact ⟨r, hr, hrp⟩
  · have hg := (always_run hp hS ψ env henv t i).1.1 r hsel.1 hsel.2
    have hK := ks_tracked S hS (downAt i) true
    have hbits := hg.1.bits
    refine ⟨?_, fun u hu1 hu8 => ?_⟩
    · have := hbits externalTag (by decide)
      show r.communities.contains externalTag = true
      rw [this]; exact hK.2.2.1
    · have hu : u ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega
      have hmem : tenantTag u ∈ tracked := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have := hbits (tenantTag u) hmem
      show (communitiesOf r).contains (tenantTag u) = true ↔ u ∈ S
      rw [show communitiesOf r = r.communities from rfl, this]
      show KS S (downAt i) true (tenantTag u) = true ↔ u ∈ S
      rw [hK.1 u hu]; simp

end FatTree.Exits.K4.Trial
