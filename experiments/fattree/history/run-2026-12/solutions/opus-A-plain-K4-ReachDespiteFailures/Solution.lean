import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Run

/-!
# RF for the fat tree with 4 pods under the policy `plain`

See `NOTES.md` for the approach. The routes a router can hold for the destination are computed
(`Data.lean`) and checked closed under updates (`Block*.lean`); then every edge router is
reached from `edge0_0` along links where the BFS distance grows by one and that avoid the failed
link (`chainB`), and the shortest routes spread along them (`Run.lean`).
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

theorem eventually_all {P : Fin N.size → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  have : ∀ l : List (Fin N.size), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, P i t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ _ h => by cases h⟩
    | cons a l ih =>
      obtain ⟨T1, h1⟩ := h a
      obtain ⟨T2, h2⟩ := ih
      refine ⟨max T1 T2, fun t ht i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h1 t (by omega)
      · exact h2 t (by omega) i hi
  obtain ⟨T, hT⟩ := this (List.finRange N.size)
  exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩

theorem chain_of_edge {a b : Nat} (ha : a < N.size) (hb : b < N.size) (i : Fin N.size)
    (hi : IsEdge N i) : chainB a b 20 i = true := by
  have h := allChains
  unfold allChainsB at h
  have h := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  have h := List.all_eq_true.mp h b (List.mem_range.mpr hb)
  have h := List.all_eq_true.mp h i (List.mem_range.mpr i.isLt)
  rw [dif_pos i.isLt] at h
  have hi' : tier (hostOf N ⟨i.val, i.isLt⟩) = some 0 := hi
  simpa [hi'] using h

theorem no_self (v : Fin N.size) : ¬ Link N v v := by
  rintro ⟨l, hl, hs⟩
  have h := noSelf
  unfold noSelfB at h
  have h := List.all_eq_true.mp h v (List.mem_range.mpr v.isLt)
  rw [getElem!_fin v] at h
  have h := Array.all_eq_true'.mp h l hl
  simp [hs] at h

end FatTree.Plain.K4.Sol

namespace FatTree.Plain.K4

open LeanBatfish LeanBatfish.Model

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  open FatTree.Plain.K4.Sol in
  intro ψ hψ env henv
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : Nat, a < N.size ∧ b < N.size ∧
      ∀ u v : Fin N.size, (u, v) ∈ bothWays N F → failedB a b u v = true := by
    match F, hk with
    | [], _ => exact ⟨0, 0, by rw [size_eq]; decide, by rw [size_eq]; decide,
        fun u v h => by simp [bothWays] at h⟩
    | [(x, y)], _ =>
      refine ⟨x, y, x.isLt, y.isLt, fun u v h => ?_⟩
      simp only [bothWays, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [failedB]
    | _ :: _ :: _, hk => simp at hk
  have hself : ∀ v, ψ.Fresh v v := fun v => hψ.2 v v fun hm => by
    simp only [bothWays, List.mem_flatMap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hm
    obtain ⟨⟨x, y⟩, hl, h⟩ := hm
    have hL := hF _ hl
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact no_self _ hL
  have hfresh : ∀ u v : Fin N.size, failedB a b u v = false → ψ.Fresh v u :=
    fun u v h => hψ.2 u v fun hm => by rw [hab u v hm] at h; cases h
  obtain ⟨T, hT⟩ := eventually_all (P := fun i t => IsEdge N i → G i (R ψ env t i)) fun i => by
    by_cases hi : IsEdge N i
    · obtain ⟨T, hT⟩ := good_chain ψ env henv a b hψ.1 hself hfresh 20 i
        (chain_of_edge ha hb i hi)
      exact ⟨T, fun t ht _ => hT t ht⟩
    · exact ⟨0, fun _ _ h => absurd h hi⟩
  refine ⟨T, fun t ht i hi => ?_⟩
  obtain ⟨⟨r, hr, hrS, _⟩, _, _⟩ := hT t ht i hi
  have := (Array.mem_filter.mp hrS).2
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨r, hr, this.1.1⟩

end FatTree.Plain.K4
