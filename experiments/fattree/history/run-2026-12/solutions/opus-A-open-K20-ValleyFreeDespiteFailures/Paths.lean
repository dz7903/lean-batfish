import experiments.fattree.runs.trial.Checks

/-!
# Link-disjoint paths and failed links

If every path of a family of pairwise link-disjoint paths uses a failed link, there are at
least as many failed links as paths (`pigeon`).
-/

namespace FatTree.Open.K20.Trial

/-- Link `f` is one of the links of path `P`, in either direction. -/
def touchB (P : List Nat) (f : Nat × Nat) : Bool :=
  (pathLinks P).any fun (u, v) => (f.1 == u && f.2 == v) || (f.1 == v && f.2 == u)

theorem length_filter_lt {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α), x ∈ l → p x = false → (l.filter p).length < l.length := by
  intro l
  induction l with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    intro x hx hpx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := List.length_filter_le p as
      omega
    · have := ih x hx hpx
      simp only [List.filter_cons, List.length_cons]
      split
      · simp only [List.length_cons]; omega
      · have := List.length_filter_le p as; omega

theorem pigeon (ps : List (List Nat)) (hdisj : ps.Pairwise fun P Q => disjB P Q = true) :
    ∀ F : List (Nat × Nat), (∀ P ∈ ps, ∃ f ∈ F, touchB P f = true) → ps.length ≤ F.length := by
  induction ps with
  | nil => intro F _; simp
  | cons P Qs ih =>
    intro F hhit
    obtain ⟨hPQ, hQs⟩ := List.pairwise_cons.mp hdisj
    obtain ⟨f0, hf0, hf0P⟩ := hhit P (List.mem_cons_self ..)
    let F' := F.filter fun f => !touchB P f
    have hlt : F'.length < F.length := length_filter_lt _ F f0 hf0 (by simp [hf0P])
    have hQ : ∀ Q ∈ Qs, ∃ f ∈ F', touchB Q f = true := by
      intro Q hQ
      obtain ⟨f, hf, hfQ⟩ := hhit Q (List.mem_cons_of_mem _ hQ)
      refine ⟨f, List.mem_filter.mpr ⟨hf, ?_⟩, hfQ⟩
      have hd := hPQ Q hQ
      simp only [Bool.not_eq_true', touchB]
      rw [Bool.eq_false_iff]
      intro hfP
      simp only [touchB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        Prod.exists] at hfP hfQ
      simp only [disjB, List.all_eq_true, Prod.forall, Bool.not_eq_true', Bool.or_eq_false_iff,
        Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hd
      obtain ⟨a, b, hab, h1⟩ := hfP
      obtain ⟨c, d, hcd, h2⟩ := hfQ
      have := hd a b hab c d hcd
      omega
    have := ih hQs F' hQ
    simp only [List.length_cons]
    omega

end FatTree.Open.K20.Trial
