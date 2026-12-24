import LeanBatfish

/-! Generic facts about runs: persistence after an update, freshness, uniform bounds. -/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Theory

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [System.run]

/-- A property that every update of `i` after `T` establishes holds of `i` from some time on. -/
theorem eventually_forever (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n)
    (Q : S.State → Prop) (T : Nat) (hlive : ψ.Live i)
    (h : ∀ s, T ≤ s → ψ.active (s + 1) i = true →
      Q (S.update i (fun k => S.run ψ env X (ψ.dataTime (s + 1) i k) k) (env (s + 1) i))) :
    ∃ T', ∀ t, T' ≤ t → Q (S.run ψ env X t i) := by
  obtain ⟨t1, hlt, hact⟩ := hlive T
  refine ⟨t1, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = t1 + d := ⟨t - t1, by omega⟩
  clear ht
  induction d with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, t1 = s + 1 := ⟨t1 - 1, by omega⟩
    rw [Nat.add_zero, run_succ, if_pos hact]
    exact h s (by omega) hact
  | succ d ih =>
    rw [← Nat.add_assoc, run_succ]
    split
    · exact h _ (by omega) ‹_›
    · exact ih

/-- What a router reads of a fresh neighbor eventually satisfies what the neighbor eventually
satisfies forever. -/
theorem fresh_reads (ψ : Schedule n) (env : S.Env) (X : S.States) {i k : Fin n}
    (hf : ψ.Fresh i k) {P : S.State → Prop} (hP : ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t k)) :
    ∃ T, ∀ s, T ≤ s → P (S.run ψ env X (ψ.dataTime s i k) k) := by
  obtain ⟨T, hT⟩ := hP
  obtain ⟨T', hT'⟩ := hf T
  exact ⟨T', fun s hs => hT _ (hT' s hs)⟩

/-- Uniform bound over the finitely many routers. -/
theorem uniform {P : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, P i t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ _ hi => by cases hi⟩
    | cons a l ih =>
      obtain ⟨T1, h1⟩ := ih
      obtain ⟨T2, h2⟩ := h a
      refine ⟨max T1 T2, fun t ht i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h2 t (by omega)
      · exact h1 t (by omega) i hi
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩

/-- Pigeonhole: a list that contains every number below `m` has at least `m` elements. -/
theorem length_ge_of_range : ∀ (m : Nat) (L : List Nat), (∀ i, i < m → i ∈ L) → m ≤ L.length
  | 0, _, _ => Nat.zero_le _
  | m + 1, L, h => by
    have hm : m ∈ L := h m (by omega)
    have ih := length_ge_of_range m (L.erase m) fun i hi =>
      (List.mem_erase_of_ne (by omega)).mpr (h i (by omega))
    rw [List.length_erase_of_mem hm] at ih
    have : 0 < L.length := List.length_pos_of_mem hm
    omega

end FatTree.Trial
