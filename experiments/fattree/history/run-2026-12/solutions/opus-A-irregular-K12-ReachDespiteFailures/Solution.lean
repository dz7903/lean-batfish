import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Run

/-!
# RF. Every edge router reaches the destination when links fail (12 pods, policy `irregular`)

See `NOTES.md` for the argument.
-/

namespace FatTree.Irregular.K12

open LeanBatfish LeanBatfish.Model

attribute [local irreducible] network

open Proof in
theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  have hedge : ∀ i : Fin n, ∃ T, ∀ t, T ≤ t → (IsEdge network i → Sel (X ψ env t i)) := by
    intro i
    by_cases hi : IsEdge network i
    · have hc : chainsCheck i.val = true := by
        have h := edges_ok
        unfold edgesCheck at h
        rw [List.all_eq_true] at h
        have := h i (List.mem_finRange i)
        unfold IsEdge at hi
        simpa [hi] using this
      unfold chainsCheck at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hlen, hall⟩, hpw⟩ := hc
      obtain ⟨c, hcm, hnh⟩ := pigeon (F.map fun f => (f.1.val, f.2.val)) (chainsFor i.val) hpw
        (by simp only [List.length_map]; omega)
      have hok := hall c hcm
      unfold chainOkB at hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hhead, hlast⟩, hsteps⟩ := hok
      match c, hhead, hlast, hsteps, hnh with
      | a :: rest, hhead, hlast, hsteps, hnh =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hev := ev_chain F hF ψ hψ env henv rest _ (ev_origin F hF ψ hψ env henv) hsteps
          (avoid_of_nohit F _ hnh)
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hlast
        rw [hlast] at hev
        obtain ⟨T, hT⟩ := hev
        refine ⟨T, fun t ht _ => ?_⟩
        have e : network.states (X ψ env t) i.val = X ψ env t i := states_fin _ i
        rw [← e]
        exact hT t ht
    · exact ⟨0, fun _ _ h => absurd h hi⟩
  obtain ⟨T, hT⟩ := ev_list hedge (List.finRange _)
  exact ⟨T, fun t ht i hi => hT t ht i (List.mem_finRange i) hi⟩

end FatTree.Irregular.K12
