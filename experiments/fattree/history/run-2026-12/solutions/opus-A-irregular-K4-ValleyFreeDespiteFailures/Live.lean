import experiments.fattree.runs.trial.Origin
import experiments.fattree.runs.trial.Generic

/-!
# Liveness: the routers of `goodList F n` eventually select a route for the destination
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem linkB_of {a b : Fin network.size} (h : FatTree.Link network a b) : linkB a b = true := by
  obtain ⟨l, hl, hs⟩ := h
  unfold linkB
  simp only [Array.any_eq_true']
  exact ⟨l, hl, by simp [hs]⟩

theorem not_self_failed (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) (i : Fin network.size) :
    (i, i) ∉ FatTree.bothWays network F := by
  intro h
  simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at h
  obtain ⟨⟨a, b⟩, hab, h⟩ := h
  have hl := hF _ hab
  have hai : a = i ∧ b = i := by
    rcases h with h | h <;> simp only [Prod.mk.injEq] at h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.2.symm, h.1.symm⟩
  obtain ⟨h1, h2⟩ := hai
  simp only [h1, h2] at hl
  have := linkB_of hl
  have hs := selfLinkB_ok
  simp only [selfLinkB, List.all_eq_true, List.mem_range] at hs
  have := hs i.val i.isLt
  simp_all

theorem live (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2)
    (ψ : Schedule network.size) (hψ : ψ.FairExcept (FatTree.bothWays network F))
    (env : network.system.Env) (henv : ∀ t i, Quiet network i (env t i)) :
    ∀ n i (hi : i < network.size), i ∈ goodList F n →
      EvF fun t => Good (network.system.run ψ env network.init t ⟨i, hi⟩) := by
  have henv' : ∀ t i, env t i = #[] := henv
  have hinv := inv_run ψ env henv
  have hconn : ∀ i, EvF fun t => Conn i (network.system.run ψ env network.init t i) := by
    intro i
    refine evf_of_updates network.system ψ env network.init i (Conn i) (hψ.1 i) 0 fun s _ => ?_
    rw [henv' s i]
    exact conn_update i _
  have hself : ∀ i, ψ.Fresh i i := fun i => hψ.2 i i (not_self_failed F hF i)
  intro n
  induction n with
  | zero =>
    intro i hi hmem
    simp only [goodList, List.mem_cons, List.mem_nil_iff, or_false] at hmem
    subst hmem
    obtain ⟨T, hT⟩ := evf_reads ψ e00 e00 (hself e00) (hconn e00)
    refine evf_of_updates network.system ψ env network.init e00 Good (hψ.1 e00) T fun s hs => ?_
    rw [henv' s e00]
    exact origin _ (fun j => hinv _ j) (hT s hs)
  | succ n ih =>
    intro i hi hmem
    simp only [goodList, List.mem_append, List.mem_filter, List.mem_range] at hmem
    rcases hmem with hmem | ⟨_, hmem⟩
    · exact ih i hi hmem
    rw [Array.getElem?_eq_getElem hi] at hmem
    simp only [Array.any_eq_true', Bool.and_eq_true] at hmem
    obtain ⟨l, hl, ⟨hin, hc⟩, hd⟩ := hmem
    split at hd
    · rename_i hks
      have hnot : (⟨l.sender, hks.1⟩, (⟨i, hi⟩ : Fin network.size)) ∉ FatTree.bothWays network F := by
        intro h; simp [h] at hd
      let k : Fin network.size := ⟨l.sender, hks.1⟩
      have hgk := ih l.sender hks.1 (by simpa using hin)
      have hrk := evf_reads ψ ⟨i, hi⟩ k (hψ.2 k ⟨i, hi⟩ hnot) hgk
      have hri := evf_reads ψ ⟨i, hi⟩ ⟨i, hi⟩ (hself _) (hconn ⟨i, hi⟩)
      obtain ⟨T, hT⟩ := evf_and hrk hri
      refine evf_of_updates network.system ψ env network.init ⟨i, hi⟩ Good (hψ.1 _) T
        fun s hs => ?_
      rw [henv' s _]
      exact hop ⟨i, hi⟩ l hl hc hks.1 _ (fun j => hinv _ j) (hT s hs).1 (hT s hs).2
    · cases hd

end FatTree.Irregular.K4.Trial
