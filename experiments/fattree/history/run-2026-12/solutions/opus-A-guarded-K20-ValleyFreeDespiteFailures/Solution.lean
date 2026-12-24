import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Proof

/-!
# VF for the fat tree with 20 pods, policy `guarded`

* Valley-free: every router keeps the routes for the destination among computed lists `U`
  (`Trial.inv`, from the library's `step_block`), all of which are valley-free (`Trial.vf_ok`).
* Edge routers select a route: `edge0_0` eventually always selects its own route
  (`Trial.ef_origin`), and this propagates along each working link of ten edge-disjoint paths
  to every edge router (`Trial.ef_path`); at most 9 failed links leave one path whole
  (`Trial.survivor`).
-/

namespace FatTree.Guarded.K20

open LeanBatfish LeanBatfish.Model

theorem ef_forall {n : Nat} {P : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, P i t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ i hi => by cases hi⟩
    | cons a as ih =>
      obtain ⟨T1, h1⟩ := ih
      obtain ⟨T2, h2⟩ := h a
      refine ⟨max T1 T2, fun t ht i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h2 t (by omega)
      · exact h1 t (by omega) i hi
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  have hedge : ∀ i : Fin network.size, ∃ T, ∀ t, T ≤ t →
      (IsEdge network i → Trial.QB (network.system.run ψ env network.init t i)) := by
    intro i
    by_cases he : IsEdge network i
    · have heB : Trial.edgeB i = true := by
        unfold IsEdge at he
        simp [Trial.edgeB, he]
      by_cases h0 : i.val = Trial.e0
      · have : i = ⟨Trial.e0, Trial.e0_lt⟩ := Fin.ext h0
        subst this
        obtain ⟨T, hT⟩ := Trial.ef_origin F hF ψ hψ env henv
        exact ⟨T, fun t ht _ => hT t ht⟩
      · obtain ⟨p, hp, halive⟩ := Trial.survivor F hk i (Trial.paths_ok i heB h0)
        have hpo := Trial.paths_ok i heB h0
        unfold Trial.pathsOkB at hpo
        simp only [Bool.and_eq_true, beq_iff_eq] at hpo
        have := List.all_eq_true.mp hpo.1.2 p hp
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        obtain ⟨⟨hhead, hlast⟩, hchain⟩ := this
        match p, hhead, hlast, hchain, halive with
        | [], hhead, _, _, _ => simp at hhead
        | a :: q, hhead, hlast, hchain, halive =>
          have ha : a = ⟨Trial.e0, Trial.e0_lt⟩ := Fin.ext (by simpa using hhead)
          subst ha
          obtain ⟨T, hT⟩ := Trial.ef_path F hF ψ hψ env henv q _
            (Trial.ef_origin F hF ψ hψ env henv) hchain halive i hlast
          exact ⟨T, fun t ht _ => hT t ht⟩
    · exact ⟨0, fun _ _ h => absurd h he⟩
  obtain ⟨T, hT⟩ := ef_forall hedge
  refine ⟨T, fun t ht => ⟨?_, ?_⟩⟩
  · intro i hi
    obtain ⟨r, hr, hrn, _⟩ := hT t ht i hi
    exact ⟨r, hr, hrn⟩
  · intro i r ⟨hr, hrn⟩
    have hK := Trial.inv ψ env henv t i
    have hrU := (Every.ofKeeps hK).2.2.1 r hr (Trial.block_dst hrn)
    exact FatTree.Trial.vf_of_vfB (Trial.vf_ok i r hrU (Trial.block_dst hrn))

end FatTree.Guarded.K20
