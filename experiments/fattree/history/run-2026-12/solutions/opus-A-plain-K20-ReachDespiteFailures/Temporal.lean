import LeanBatfish.Theory.Dynamics

/-! Eventually-forever properties of one router, from those of the routers it reads. -/

namespace FatTree.Plain.K20.Proof

open LeanBatfish.Theory

variable {n : Nat} (S : System n)

/-- A property of router `i` holds from some time on. -/
def EvFor (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n) (P : S.State → Prop) : Prop :=
  ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t i)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i = if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else S.run ψ env X t i := by
  rw [System.run]

theorem evFor_all {ψ : Schedule n} {env : S.Env} {X : S.States} :
    ∀ (ks : List (Fin n)) (Q : Fin n → S.State → Prop), (∀ k ∈ ks, EvFor S ψ env X k (Q k)) →
      ∃ T, ∀ k ∈ ks, ∀ t, T ≤ t → Q k (S.run ψ env X t k)
  | [], _, _ => ⟨0, by simp⟩
  | k :: ks, Q, h => by
    obtain ⟨T1, h1⟩ := h k (by simp)
    obtain ⟨T2, h2⟩ := evFor_all ks Q (fun j hj => h j (by simp [hj]))
    refine ⟨max T1 T2, fun j hj t ht => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h1 t (by omega)
    · exact h2 j hj t (by omega)

theorem fresh_all {ψ : Schedule n} {v : Fin n} (T : Nat) :
    ∀ (ks : List (Fin n)), (∀ k ∈ ks, ψ.Fresh v k) →
      ∃ T', ∀ k ∈ ks, ∀ s, T' ≤ s → T ≤ ψ.dataTime s v k
  | [], _ => ⟨0, by simp⟩
  | k :: ks, h => by
    obtain ⟨T1, h1⟩ := h k (by simp) T
    obtain ⟨T2, h2⟩ := fresh_all T ks (fun j hj => h j (by simp [hj]))
    refine ⟨max T1 T2, fun j hj s hs => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h1 s (by omega)
    · exact h2 j hj s (by omega)

/-- **From the routers it reads to the router.** If, once the routers `ks` satisfy `Q`, every
update of `v` gives `P` (given an invariant `I` of all routers), router `v` updates infinitely
often and reads `ks` over working links, then `P` holds of `v` from some time on. -/
theorem evFor_of_reads {ψ : Schedule n} {env : S.Env} {X : S.States}
    (I : Fin n → S.State → Prop) (hI : ∀ t j, I j (S.run ψ env X t j))
    (v : Fin n) (ks : List (Fin n)) (Q : Fin n → S.State → Prop) (P : S.State → Prop)
    (hQ : ∀ k ∈ ks, EvFor S ψ env X k (Q k)) (hF : ∀ k ∈ ks, ψ.Fresh v k) (hL : ψ.Live v)
    (hupd : ∀ (Y : S.States) t, (∀ j, I j (Y j)) → (∀ k ∈ ks, Q k (Y k)) →
      P (S.update v Y (env t v))) :
    EvFor S ψ env X v P := by
  obtain ⟨T0, h0⟩ := evFor_all S ks Q hQ
  obtain ⟨T1, h1⟩ := fresh_all (v := v) T0 ks hF
  obtain ⟨t2, ht2, hact⟩ := hL T1
  -- each update from `t2` on reads states satisfying `Q`
  have hstep : ∀ t, T1 ≤ t → ψ.active (t + 1) v = true →
      P (S.run ψ env X (t + 1) v) := by
    intro t ht ha
    rw [run_succ, if_pos ha]
    exact hupd _ _ (fun j => hI _ j) (fun k hk => h0 k hk _ (h1 k hk _ (by omega)))
  refine ⟨t2, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = t2 + d := ⟨t - t2, by omega⟩
  induction d with
  | zero =>
    obtain ⟨t1, rfl⟩ : ∃ t1, t2 = t1 + 1 := ⟨t2 - 1, by omega⟩
    exact hstep t1 (by omega) hact
  | succ d ih =>
    have ih := ih (by omega)
    rw [show t2 + (d + 1) = (t2 + d) + 1 by omega]
    by_cases ha : ψ.active (t2 + d + 1) v = true
    · exact hstep _ (by omega) ha
    · rw [run_succ, if_neg ha]; exact ih

end FatTree.Plain.K20.Proof
