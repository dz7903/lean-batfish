import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Concrete

/-!
# RF for the fat tree with 12 pods, policy `plain`

See `NOTES.md`. Every edge router has six link-disjoint shortest paths from `edge0_0`, one per
aggregation index; five failed links leave one of them working, and along it each router
eventually selects a shortest route for the destination (`FatTreeTrial.live_of_reach`).
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem finite_max {n : Nat} (Q : Fin n → Nat → Prop) (h : ∀ i, ∃ T, ∀ t, T ≤ t → Q i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, Q i t := by
  suffices hL : ∀ L : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ L, Q i t by
    obtain ⟨T, hT⟩ := hL (List.finRange n)
    exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩
  intro L
  induction L with
  | nil => exact ⟨0, fun _ _ _ hi => absurd hi (by simp)⟩
  | cons a L ih =>
    obtain ⟨T1, h1⟩ := ih
    obtain ⟨T2, h2⟩ := h a
    refine ⟨max T1 T2, fun t ht i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h2 t (by omega)
    · exact h1 t (by omega) i hi

end FatTreeTrial

namespace FatTree.Plain.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTreeTrial FatTreeTrial.K12

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  obtain ⟨H, H2⟩ := hyp_of stepCheck_ok routersB_ok linksB_ok e0B_ok
  intro ψ hψ env henv
  have henv' : ∀ t i, env t i = #[] := henv
  -- No router has a link to itself.
  have hself : ∀ i, (i, i) ∉ bothWays network F := by
    intro i hi
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨⟨u, v⟩, huv, hi⟩ := hi
    have hii : (i, i) ∈ F := by
      rcases hi with hi | hi
      · rw [hi]; exact huv
      · simp only [Prod.mk.injEq] at hi; obtain ⟨h1, h2⟩ := hi; subst h1; subst h2; exact huv
    obtain ⟨l, hl, hls⟩ := hF _ hii
    have := (linkCheck_parts (linkCheck_at linksB_ok i hl)).2.2.2.2.2.2.2.2.2.2.2.2.2
    exact this hls
  have hlt : e0 < network.size := (e0B_parts e0B_ok).1
  -- Every edge router is reached along working links.
  have hreach : ∀ i : Fin network.size, IsEdge network i →
      Reach network e0 D (bothWays network F) i := by
    intro i hi
    have he := edgesB_ok
    simp only [edgesB, List.all_eq_true, List.mem_range] at he
    have he := he i.val i.isLt
    simp only [i.isLt, ↓reduceDIte, Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
      beq_iff_eq] at he
    rcases he with he | ⟨⟨p, x⟩, hpx, hidx⟩
    · exact absurd hi he
    have hp := pathsB_ok
    simp only [pathsB, List.all_eq_true, List.mem_range] at hp
    obtain ⟨g, hg6, hgG⟩ := pigeon6 (F.filterMap fun q => grp p x q.1.val q.2.val)
      (Nat.le_trans (List.length_filterMap_le _ _) hk)
    have hpg := hp (p, x) hpx g hg6
    simp only [Bool.and_eq_true, beq_iff_eq] at hpg
    obtain ⟨⟨hchain, hgrp⟩, hlast⟩ := hpg
    have hnf := noFail_of_group network (grp p x) g F hgG (pathOf p x g) e0 hgrp
    obtain ⟨hm, hr⟩ := reach_chain network e0 D (bothWays network F) (pathOf p x g) ⟨e0, hlt⟩
      (Reach.base _ rfl) hchain hnf _ hlast
    have : (⟨idx s!"edge{p}_{x}", hm⟩ : Fin network.size) = i := Fin.ext hidx
    rw [← this]; exact hr
  have hev : ∀ i : Fin network.size, ∃ T, ∀ t, T ≤ t → (IsEdge network i →
      ∃ r, Selects (network.system.run ψ env network.init t i) r) := by
    intro i
    by_cases hi : IsEdge network i
    · obtain ⟨T, hT⟩ := live_of_reach H H2 _ hself ψ hψ env henv' i (hreach i hi)
      refine ⟨T, fun t ht _ => ?_⟩
      obtain ⟨⟨b, hb, hbn⟩, _⟩ := hT t ht
      exact ⟨b, hb, hbn⟩
    · exact ⟨0, fun _ _ h => absurd h hi⟩
  obtain ⟨T, hT⟩ := finite_max _ hev
  exact ⟨T, fun t ht i hi => hT t ht i hi⟩

end FatTree.Plain.K12
