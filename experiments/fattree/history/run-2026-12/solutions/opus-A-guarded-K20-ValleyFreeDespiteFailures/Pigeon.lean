/-! Pigeonhole: pairwise disjoint items each hit by some element of `F` are at most as many as
`F`. -/

namespace FatTree.Trial

theorem pigeon {α β : Type} [DecidableEq β] (hits : α → β → Prop) :
    ∀ (paths : List α) (F : List β),
      paths.Pairwise (fun a b => ∀ f, hits a f → hits b f → False) →
      (∀ a ∈ paths, ∃ f ∈ F, hits a f) → paths.length ≤ F.length := by
  intro paths
  induction paths with
  | nil => intros; simp
  | cons a as ih =>
    intro F hdisj hall
    obtain ⟨f, hf, haf⟩ := hall a List.mem_cons_self
    have hrest := List.pairwise_cons.mp hdisj
    have := ih (F.erase f) hrest.2 (fun b hb => by
      obtain ⟨g, hg, hbg⟩ := hall b (List.mem_cons_of_mem _ hb)
      refine ⟨g, ?_, hbg⟩
      have hne : g ≠ f := by
        rintro rfl
        exact hrest.1 b hb g haf hbg
      exact (List.mem_erase_of_ne hne).mpr hg)
    rw [List.length_erase_of_mem hf] at this
    have : 0 < F.length := List.length_pos_of_mem hf
    simp only [List.length_cons]
    omega

end FatTree.Trial
