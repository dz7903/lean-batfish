import LeanBatfish.Theory.Dynamics

/-!
# Eventual properties of runs

* `ev_list`: finitely many properties that each hold from some time on hold together from some
  time on.
* `ev_of_updates`: a property that every update of a live router gives, from some time on,
  holds of the router from some time on.
* `ev_propagate`: a router that reads, on working links, routers whose states eventually
  satisfy what its update needs, eventually satisfies what the update gives.
* `exists_not_mem`: a list shorter than `n` misses some number below `n`.
-/

namespace FatTree.Guarded.K12.Sol

open LeanBatfish.Theory

variable {n : Nat}

theorem ev_list {α : Type} (P : α → Nat → Prop) :
    ∀ (l : List α), (∀ a ∈ l, ∃ T, ∀ t, T ≤ t → P a t) → ∃ T, ∀ a ∈ l, ∀ t, T ≤ t → P a t
  | [], _ => ⟨0, by simp⟩
  | a :: l, h => by
    obtain ⟨T1, h1⟩ := h a (by simp)
    obtain ⟨T2, h2⟩ := ev_list P l fun b hb => h b (by simp [hb])
    refine ⟨max T1 T2, fun b hb t ht => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h1 t (by omega)
    · exact h2 b hb t (by omega)

theorem ev_fin (P : Fin n → Nat → Prop) (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  obtain ⟨T, hT⟩ := ev_list P (List.finRange n) fun i _ => h i
  exact ⟨T, fun t ht i => hT i (List.mem_finRange i) t ht⟩

variable (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (j : Fin n) :
    S.run ψ env X (t + 1) j =
      if ψ.active (t + 1) j then
        S.update j (fun k => S.run ψ env X (ψ.dataTime (t + 1) j k) k) (env (t + 1) j)
      else S.run ψ env X t j := by
  rw [System.run]

theorem ev_of_updates {ψ : Schedule n} {env : S.Env} {X : S.States} {j : Fin n}
    (hlive : ψ.Live j) (P : S.State → Prop) (T0 : Nat)
    (h : ∀ s, T0 ≤ s → ψ.active (s + 1) j = true →
      P (S.update j (fun k => S.run ψ env X (ψ.dataTime (s + 1) j k) k) (env (s + 1) j))) :
    ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t j) := by
  obtain ⟨t', ht', hact⟩ := hlive T0
  refine ⟨t', fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = t' + d := ⟨t - t', by omega⟩
  induction d with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    rw [run_succ, hact]
    exact h s (by omega) hact
  | succ d ih =>
    rw [← Nat.add_assoc, run_succ]
    split
    · exact h (t' + d) (by omega) ‹_›
    · exact ih (by omega)

theorem fresh_list {ψ : Schedule n} {j : Fin n} (l : List (Fin n)) (hf : ∀ k ∈ l, ψ.Fresh j k)
    (T : Nat) : ∃ t', ∀ s, t' ≤ s → ∀ k ∈ l, T ≤ ψ.dataTime s j k := by
  obtain ⟨t', h⟩ := ev_list (fun k s => T ≤ ψ.dataTime s j k) l fun k hk => hf k hk T
  exact ⟨t', fun s hs k hk => h k hk s hs⟩

theorem ev_propagate {ψ : Schedule n} {env : S.Env} {X : S.States} {j : Fin n}
    (hlive : ψ.Live j) (I : Fin n → S.State → Prop) (hI : ∀ t k, I k (S.run ψ env X t k))
    (Q : Fin n → S.State → Prop) (deps : List (Fin n)) (hfresh : ∀ k ∈ deps, ψ.Fresh j k)
    (hev : ∀ k ∈ deps, ∃ T, ∀ t, T ≤ t → Q k (S.run ψ env X t k))
    (Adm : Fin n → S.Input → Prop) (henv : ∀ t i, Adm i (env t i)) (P : S.State → Prop)
    (hstep : ∀ (Y : S.States) x, Adm j x → (∀ k, I k (Y k)) → (∀ k ∈ deps, Q k (Y k)) →
      P (S.update j Y x)) :
    ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t j) := by
  obtain ⟨T, hT⟩ := ev_list (fun k t => Q k (S.run ψ env X t k)) deps hev
  obtain ⟨t', ht'⟩ := fresh_list deps hfresh T
  refine ev_of_updates S hlive P t' fun s hs _ => hstep _ _ (henv _ _) (fun k => hI _ k) fun k hk => ?_
  exact hT k hk _ (ht' (s + 1) (by omega) k hk)

theorem exists_not_mem : ∀ (m : Nat) (l : List Nat), l.length < m → ∃ g, g < m ∧ g ∉ l
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, l, h => by
    by_cases hm : m ∈ l
    · have hlen : (l.erase m).length < m := by
        have := List.length_pos_of_mem hm
        rw [List.length_erase_of_mem hm]; omega
      obtain ⟨g, hg, hgl⟩ := exists_not_mem m (l.erase m) hlen
      refine ⟨g, by omega, fun hgl' => hgl ?_⟩
      exact (List.mem_erase_of_ne (Nat.ne_of_lt hg)).mpr hgl'
    · exact ⟨m, by omega, hm⟩

end FatTree.Guarded.K12.Sol
