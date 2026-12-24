import experiments.fattree.runs.trial.Dyn

/-! Among 20 link-disjoint paths, 19 failed links leave one intact. -/

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem edgeIn_iff {a b : Nat} {p : List Nat} :
    edgeIn a b p = true ↔ ∃ q ∈ pairs p, (a = q.1 ∧ b = q.2) ∨ (a = q.2 ∧ b = q.1) := by
  unfold edgeIn
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

theorem edgeIn_of_pair {a b : Nat} {p : List Nat} {q : Nat × Nat} (hq : q ∈ pairs p)
    (h : (a = q.1 ∧ b = q.2) ∨ (a = q.2 ∧ b = q.1)) : edgeIn a b p = true :=
  edgeIn_iff.mpr ⟨q, hq, h⟩

theorem pathsCheck_facts {e : Nat} (h : pathsCheck e = true) :
    (∀ t < 20, chainOk (pathOf e t) = true ∧ (pathOf e t).head? = some e) ∧
    (∀ t1 < 20, ∀ t2 < 20, t1 ≠ t2 → ∀ q ∈ pairs (pathOf e t1), edgeIn q.1 q.2 (pathOf e t2) = false) := by
  unfold pathsCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  refine ⟨fun t ht => ⟨(h.1 t ht).1, (h.1 t ht).2⟩, fun t1 h1 t2 h2 hne q hq => ?_⟩
  rcases h.2 t1 h1 t2 h2 with h' | h'
  · exact absurd h' hne
  · exact h' q hq

def firstHit (e : Nat) (f : Nat × Nat) : Option Nat :=
  (List.range 20).find? fun t => edgeIn f.1 f.2 (pathOf e t)

theorem pigeon {e : Nat} (hpc : pathsCheck e = true) (F : List (Nat × Nat)) (hF : F.length ≤ 19) :
    ∃ t < 20, ∀ f ∈ F, edgeIn f.1 f.2 (pathOf e t) = false := by
  obtain ⟨_, hdis⟩ := pathsCheck_facts hpc
  have hsub : (∀ t < 20, ∃ f ∈ F, edgeIn f.1 f.2 (pathOf e t) = true) → List.range 20 ⊆ F.filterMap (firstHit e) := by
    intro hall t ht
    have ht' := List.mem_range.mp ht
    obtain ⟨f, hf, hft⟩ := hall t ht'
    cases hg : firstHit e f with
    | none =>
      unfold firstHit at hg
      have := List.find?_eq_none.mp hg t ht
      simp [hft] at this
    | some t' =>
      have hg' := hg
      unfold firstHit at hg'
      have ht'm := List.mem_range.mp (List.mem_of_find?_eq_some hg')
      have hft' := List.find?_some hg'
      by_cases heq : t' = t
      · subst heq
        exact List.mem_filterMap.mpr ⟨f, hf, hg⟩
      · exfalso
        obtain ⟨q, hq, hfq⟩ := edgeIn_iff.mp hft
        have := hdis t ht' t' ht'm (Ne.symm heq) q hq
        have h2 : edgeIn q.1 q.2 (pathOf e t') = true := by
          obtain ⟨q', hq', hfq'⟩ := edgeIn_iff.mp hft'
          refine edgeIn_of_pair hq' ?_
          rcases hfq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfq' with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact Or.inl ⟨h1 ▸ h3, h2 ▸ h4⟩
          · exact Or.inr ⟨h1 ▸ h3, h2 ▸ h4⟩
          · exact Or.inr ⟨h2 ▸ h4, h1 ▸ h3⟩
          · exact Or.inl ⟨h2 ▸ h4, h1 ▸ h3⟩
        rw [this] at h2; cases h2
  refine Classical.byContradiction fun hcon => ?_
  have hall : ∀ t < 20, ∃ f ∈ F, edgeIn f.1 f.2 (pathOf e t) = true := by
    intro t ht
    refine Classical.byContradiction fun h' => ?_
    apply hcon
    refine ⟨t, ht, fun f hf => ?_⟩
    cases hx : edgeIn f.1 f.2 (pathOf e t)
    · rfl
    · exact absurd ⟨f, hf, hx⟩ h'
  have hle := List.Nodup.length_le_of_subset List.nodup_range (hsub hall)
  have := List.length_filterMap_le (firstHit e) F
  simp at hle
  omega

end FatTree.Plain.K40.Proof
