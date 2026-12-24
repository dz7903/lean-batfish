/-!
# Link-disjoint paths and failed links

With fewer failed links than pairwise link-disjoint paths, some path has no failed link.
-/

namespace FatTree.Trial

variable {α : Type} [DecidableEq α]

/-- Link `l` (in either direction) is one of the links of `P`. -/
def Hit (l : α × α) (P : List (α × α)) : Prop := ∃ e ∈ P, e = l ∨ e = l.swap

instance (l : α × α) (P : List (α × α)) : Decidable (Hit l P) :=
  inferInstanceAs (Decidable (∃ e ∈ P, e = l ∨ e = l.swap))

/-- Paths `P` and `Q` share no link, in either direction. -/
def Disjoint (P Q : List (α × α)) : Prop := ∀ e ∈ P, ∀ e' ∈ Q, e ≠ e' ∧ e ≠ e'.swap

instance : DecidableRel (Disjoint (α := α)) := fun P Q =>
  inferInstanceAs (Decidable (∀ e ∈ P, ∀ e' ∈ Q, e ≠ e' ∧ e ≠ e'.swap))

theorem not_hit_of_hit {l : α × α} {P Q : List (α × α)} (hd : Disjoint P Q) (hP : Hit l P) :
    ¬ Hit l Q := by
  rintro ⟨e', he', h'⟩
  obtain ⟨e, he, h⟩ := hP
  have := hd e he e' he'
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact this.1 rfl
  · exact this.2 (by simp [Prod.swap])
  · exact this.2 (by simp [Prod.swap])
  · exact this.1 rfl

theorem length_filter_hit (l : α × α) :
    ∀ (Ps : List (List (α × α))), Ps.Pairwise Disjoint →
      Ps.length ≤ (Ps.filter (fun P => !decide (Hit l P))).length + 1
  | [], _ => by simp
  | P :: rest, h => by
    rw [List.pairwise_cons] at h
    by_cases hP : Hit l P
    · have : rest.filter (fun P => !decide (Hit l P)) = rest := by
        rw [List.filter_eq_self]
        intro Q hQ
        simp [not_hit_of_hit (h.1 Q hQ) hP]
      simp [List.filter_cons, hP, this]
    · have := length_filter_hit l rest h.2
      simp [List.filter_cons, hP]
      omega

/-- **Pigeonhole.** Fewer failed links than pairwise disjoint paths leave a path without
failed links. -/
theorem exists_clean :
    ∀ (F : List (α × α)) (Ps : List (List (α × α))), Ps.Pairwise Disjoint →
      F.length < Ps.length → ∃ P ∈ Ps, ∀ e ∈ P, e ∉ F ∧ e.swap ∉ F
  | [], Ps, _, h => by
    match Ps, h with
    | P :: _, _ => exact ⟨P, List.mem_cons_self .., fun _ _ => by simp⟩
  | l :: F, Ps, hd, h => by
    have hlen := length_filter_hit l Ps hd
    obtain ⟨P, hP, hcl⟩ := exists_clean F (Ps.filter (fun P => !decide (Hit l P)))
      (hd.filter _) (by simp at h; omega)
    rw [List.mem_filter] at hP
    have hnh : ¬ Hit l P := by simpa using hP.2
    refine ⟨P, hP.1, fun e he => ⟨?_, ?_⟩⟩
    · rw [List.mem_cons]
      rintro (rfl | h')
      · exact hnh ⟨e, he, Or.inl rfl⟩
      · exact (hcl e he).1 h'
    · rw [List.mem_cons]
      rintro (h' | h')
      · exact hnh ⟨e, he, Or.inr (by rw [← h']; simp [Prod.swap])⟩
      · exact (hcl e he).2 h'

end FatTree.Trial
