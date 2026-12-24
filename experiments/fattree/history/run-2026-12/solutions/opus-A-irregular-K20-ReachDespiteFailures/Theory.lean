import LeanBatfish

/-!
# Generic facts about runs and a pigeonhole lemma
-/

namespace FatTree.Sol

open LeanBatfish.Theory

section
variable {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X0 : S.States)

theorem run_succ (t : Nat) (i : Fin n) : S.run ψ env X0 (t + 1) i =
    if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X0 (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else S.run ψ env X0 t i := by
  rw [System.run]

/-- If every update of a live router `b` after time `T` satisfies `Q`, eventually `b` always
satisfies `Q`. -/
theorem eventually_of_updates {b : Fin n} (hlive : ψ.Live b) (Q : S.State → Prop) (T : Nat)
    (hT : ∀ t, T ≤ t → ψ.active (t + 1) b = true →
      Q (S.update b (fun k => S.run ψ env X0 (ψ.dataTime (t + 1) b k) k) (env (t + 1) b))) :
    ∃ T', ∀ t, T' ≤ t → Q (S.run ψ env X0 t b) := by
  obtain ⟨t1, ht1, hact⟩ := hlive T
  refine ⟨t1, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero =>
    obtain ⟨t0, rfl⟩ : ∃ t0, t1 = t0 + 1 := ⟨t1 - 1, by omega⟩
    rw [run_succ, if_pos hact]
    exact hT t0 (by omega) hact
  | succ k ih =>
    rw [show t1 + (k + 1) = (t1 + k) + 1 by omega, run_succ]
    split
    · exact hT _ (by omega) ‹_›
    · exact ih (by omega)

/-- Propagation: if `b` is live, reads `a` and itself freshly, an invariant `KB` holds, `A`
eventually always holds of `a`, `B` of `b`, and an update of `b` from states where they hold
gives `C`, then `C` eventually always holds of `b`. -/
theorem propagate {a b : Fin n} (hlive : ψ.Live b) (hfa : ψ.Fresh b a) (hfb : ψ.Fresh b b)
    (KB : Fin n → S.State → Prop) (hKB : ∀ t k, KB k (S.run ψ env X0 t k))
    (A B C : S.State → Prop)
    (hA : ∃ T, ∀ t, T ≤ t → A (S.run ψ env X0 t a))
    (hB : ∃ T, ∀ t, T ≤ t → B (S.run ψ env X0 t b))
    (hstep : ∀ (Y : S.States) t, (∀ k, KB k (Y k)) → A (Y a) → B (Y b) →
      C (S.update b Y (env (t + 1) b))) :
    ∃ T, ∀ t, T ≤ t → C (S.run ψ env X0 t b) := by
  obtain ⟨Ta, hTa⟩ := hA
  obtain ⟨Tb, hTb⟩ := hB
  obtain ⟨t1, ht1⟩ := hfa Ta
  obtain ⟨t2, ht2⟩ := hfb Tb
  refine eventually_of_updates S ψ env X0 hlive C (t1 + t2) fun t ht _ => ?_
  exact hstep _ _ (fun k => hKB _ k) (hTa _ (ht1 _ (by omega))) (hTb _ (ht2 _ (by omega)))

end

/-- A bound for finitely many routers. -/
theorem uniform_bound {n : Nat} {P : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  suffices ∀ m, ∃ T, ∀ t, T ≤ t → ∀ i : Fin n, i.val < m → P i t by
    obtain ⟨T, hT⟩ := this n
    exact ⟨T, fun t ht i => hT t ht i i.isLt⟩
  intro m
  induction m with
  | zero => exact ⟨0, fun _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨T1, h1⟩ := ih
    by_cases hm : m < n
    · obtain ⟨T2, h2⟩ := h ⟨m, hm⟩
      refine ⟨T1 + T2, fun t ht i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h1 t (by omega) i hi
      · have : i = ⟨m, hm⟩ := Fin.ext hi
        subst this; exact h2 t (by omega)
    · exact ⟨T1, fun t ht i hi => h1 t ht i (by have := i.isLt; omega)⟩

/-! ## Pigeonhole -/

theorem touch_trans {α : Type} {e e' f : α × α} (h1 : e = f ∨ e = f.swap) (h2 : e' = f ∨ e' = f.swap) :
    e = e' ∨ e = e'.swap := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp

/-- Among pairwise link-disjoint lists of links, more than the failed links, one has no failed
link (in either direction). -/
theorem exists_untouched {α : Type} [DecidableEq α] :
    ∀ (E : List (List (α × α))) (F : List (α × α)),
    E.Pairwise (fun A B => ∀ e ∈ A, ∀ e' ∈ B, e ≠ e' ∧ e ≠ e'.swap) → F.length < E.length →
    ∃ A ∈ E, ∀ e ∈ A, ∀ f ∈ F, e ≠ f ∧ e ≠ f.swap
  | [], F, _, h => by simp at h
  | A :: E, F, hp, hlen => by
    by_cases hA : ∀ e ∈ A, ∀ f ∈ F, e ≠ f ∧ e ≠ f.swap
    · exact ⟨A, List.mem_cons_self, hA⟩
    · have : ∃ e ∈ A, ∃ f ∈ F, e = f ∨ e = f.swap := by
        apply Classical.byContradiction
        intro hne
        apply hA
        intro e he f hf
        refine ⟨fun h => hne ⟨e, he, f, hf, Or.inl h⟩, fun h => hne ⟨e, he, f, hf, Or.inr h⟩⟩
      obtain ⟨e, he, f, hf, hef⟩ := this
      have hp' := List.pairwise_cons.mp hp
      have hlen' : (F.erase f).length < E.length := by
        rw [List.length_erase_of_mem hf]; have := List.length_pos_of_mem hf
        simp only [List.length_cons] at hlen; omega
      obtain ⟨B, hB, hBu⟩ := exists_untouched E (F.erase f) hp'.2 hlen'
      refine ⟨B, List.mem_cons_of_mem _ hB, fun e' he' f' hf' => ?_⟩
      by_cases hff : f' = f
      · subst hff
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := touch_trans hef (Or.inl h)
          have := hp'.1 B hB e he e' he'
          rcases this with ⟨h1, h2⟩
          rcases touch_trans hef (Or.inl h) with h3 | h3 <;> simp_all
        · have := hp'.1 B hB e he e' he'
          rcases touch_trans hef (Or.inr h) with h3 | h3 <;> simp_all
      · exact hBu e' he' f' ((List.mem_erase_of_ne hff).mpr hf')

end FatTree.Sol
