import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Final

/-!
# VF for the fat tree with 40 pods, policy `plain`

See `NOTES.md` for the outline. Every BGP route for the destination is a route along a walk
to `edge0_0` (`Proof.inv_run`); every edge router has, among 20 link-disjoint shortest paths
to `edge0_0`, one with no failed link (`Proof.pigeon`), along which updates eventually make it
select only shortest routes (`Proof.chain_ev`); and shortest routes are valley-free
(`Proof.vf_of`).
-/

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

attribute [local irreducible] oIdx network

theorem le_sum_map {α : Type} (f : α → Nat) : ∀ (l : List α) (x : α), x ∈ l → f x ≤ (l.map f).sum := by
  intro l
  induction l with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    intro x hx
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih x hx; omega

theorem uniform {n : Nat} {P : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  let Tf : Fin n → Nat := fun i => Classical.choose (h i)
  refine ⟨((List.finRange n).map Tf).sum, fun t ht i => ?_⟩
  have hle := le_sum_map Tf (List.finRange n) i (List.mem_finRange i)
  exact Classical.choose_spec (h i) t (Nat.le_trans hle ht)

theorem bothWays_mem {F : List (Fin network.size × Fin network.size)} {u v : Fin network.size}
    (h : (u, v) ∈ bothWays network F) : ∃ f ∈ F, (f.1 = u ∧ f.2 = v) ∨ (f.2 = u ∧ f.1 = v) := by
  unfold bothWays at h
  simp only [List.mem_flatMap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  obtain ⟨⟨a, b⟩, hf, hab⟩ := h
  refine ⟨(a, b), hf, ?_⟩
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

end FatTree.Plain.K40.Proof

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) := by
  open Proof in
  intro ψ hψ env henv
  have hlive := hψ.1
  have hfresh : ∀ u v, (u, v) ∉ bothWays network F → ψ.Fresh v u := hψ.2
  have hself : ∀ k, ψ.Fresh k k := by
    intro k
    refine hfresh k k fun hmem => ?_
    obtain ⟨f, hf, hfk⟩ := bothWays_mem hmem
    have heq : f.1 = f.2 := by
      rcases hfk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]
    obtain ⟨l, hl, hls⟩ := hF f hf
    have hlf := lfacts ((rfacts f.1.isLt).links l hl)
    exact hlf.ne (by rw [hls, heq])
  have hev : ∀ i : Fin network.size, ∃ T, ∀ t, T ≤ t →
      (IsEdge network i → Stage i (R ψ env t i)) := by
    intro i
    by_cases hedge : IsEdge network i
    · have hstage : EvStage ψ env i := by
        by_cases ho : (i : Nat) = oIdx
        · exact ev_o ψ env henv i ho hlive (hself i)
        · have hpc : pathsCheck i = true := by
            have h := allPaths_true
            unfold allPaths at h
            simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
              beq_iff_eq] at h
            rcases h i i.isLt with (h | h) | h
            · exact absurd (tierN_edge hedge) h
            · exact absurd h ho
            · exact h
          obtain ⟨t0, ht0, hno⟩ := pigeon hpc (F.map fun f => ((f.1 : Nat), (f.2 : Nat)))
            (by simpa using hk)
          obtain ⟨hc, hhead⟩ := (pathsCheck_facts hpc).1 t0 ht0
          obtain ⟨hu, hev⟩ := chain_ev ψ env henv hlive hself (pathOf i t0) hc
            (fun q hq hu hv => by
              refine hfresh ⟨q.2, hv⟩ ⟨q.1, hu⟩ fun hmem => ?_
              obtain ⟨f, hf, hfq⟩ := bothWays_mem hmem
              have hx := hno ((f.1 : Nat), (f.2 : Nat)) (List.mem_map_of_mem hf)
              have hy : edgeIn (f.1 : Nat) (f.2 : Nat) (pathOf i t0) = true := by
                refine edgeIn_of_pair hq ?_
                rcases hfq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
                · exact Or.inl ⟨by rw [h2], by rw [h1]⟩
              simp only at hx
              rw [hx] at hy; cases hy)
            i hhead
          exact hev
      obtain ⟨T, hT⟩ := hstage
      exact ⟨T, fun t ht _ => hT t ht⟩
    · exact ⟨0, fun t _ h => absurd h hedge⟩
  obtain ⟨T, hT⟩ := uniform hev
  refine ⟨T, fun t ht i hedge => ?_⟩
  have hst := hT t ht i hedge
  have hinv := inv_run ψ env henv t i
  obtain ⟨⟨r, hr, hrd⟩, hall⟩ := hst
  exact ⟨⟨r, hr, hrd⟩, fun r' ⟨hr', hrd'⟩ => vf_of i hedge (hinv.2.2.1 r' hr' hrd') (hall r' hr' hrd')⟩

end FatTree.Plain.K40
