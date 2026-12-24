import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import experiments.fattree.runs.trial.Checks2

/-!
# RF for the fat tree with 12 pods under the policy `open`

See `NOTES.md` for the structure of the proof.
-/

namespace FatTree.Open.K12

open LeanBatfish LeanBatfish.Model

namespace Sol

open LeanBatfish.Theory

theorem fromOrigin_of {r : Route} (h : fromOriginB r = true) : FromOrigin r := by
  unfold fromOriginB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    split at h
    · rename_i re hre
      exact ⟨re, hre, h⟩
    · cases h

theorem self_fresh {N : Network} (hns : noSelfB N = true) {ψ : Schedule N.size}
    (F : List (Fin N.size × Fin N.size))
    (hF : ∀ l ∈ F, Link N l.1 l.2) (hψ : ψ.FairExcept (bothWays N F))
    (i : Fin N.size) : ψ.Fresh i i := by
  apply hψ.2 i i
  intro hm
  unfold bothWays at hm
  obtain ⟨⟨a, b⟩, hl, hm⟩ := List.mem_flatMap.mp hm
  have hab : a = i ∧ b = i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.symm, h2.symm⟩
    · exact ⟨h2.symm, h1.symm⟩
  obtain ⟨rfl, rfl⟩ := hab
  obtain ⟨l, hl, hs⟩ := hF _ hl
  have := allFin_spec hns b
  simp only [Array.all_eq_true'] at this
  have := this l hl
  simp at hs; simp [hs] at this

end Sol

open Sol in
theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ReachOriginDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  have S : Setup network U ψ env := ⟨chk_step, chk_block, chk_index, chk_wan, henv, hψ.1⟩
  have hedges := ea_edges S F hk hψ.2 (self_fresh chk_noself F hF hψ) ⟨oIdx, chk_o⟩ chk_origin_router
    pathsOf chk_edges
  obtain ⟨T, hT⟩ := network.system.ea_common ψ env network.init
    ((List.finRange network.size).map fun i => (i, fun x => IsEdge network i → Sol.Has x)) (by
      intro d hd
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
      by_cases hi : IsEdge network i
      · obtain ⟨T, hT⟩ := hedges i hi
        exact ⟨T, fun t ht _ => hT t ht⟩
      · exact ⟨0, fun _ _ h => absurd h hi⟩)
  refine ⟨T, fun t ht => ⟨?_, ?_⟩⟩
  · intro i hi
    obtain ⟨y, hy, hyd, _⟩ := hT (i, fun x => IsEdge network i → Sol.Has x)
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩) t ht hi
    exact ⟨y, hy, hyd⟩
  · intro i r ⟨hr, hrd⟩
    have hU := mem_U_of_keeps (S.inv t i).1 hr hrd
    have := allFin_spec chk_origin i
    simp only [Array.all_eq_true'] at this
    have := this r hU
    simp only [hrd, bne_self_eq_false, Bool.false_or] at this
    exact fromOrigin_of this

end FatTree.Open.K12
