import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Proof

/-!
# VF for the fat tree with 20 pods under the policy `open`

The proof is in `Proof.lean` (see `NOTES.md`).
-/

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  have hev : ∀ i : Fin network.size, ∃ T, ∀ t, T ≤ t →
      (IsEdge network i → ∃ r, Selects (network.system.run ψ env network.init t i) r) := by
    intro i
    by_cases hi : IsEdge network i
    · obtain ⟨T, hT⟩ := Trial.ea_edge F hF ψ hψ env henv hk i hi
      refine ⟨T, fun t ht _ => ?_⟩
      obtain ⟨r, hr, hrd, _⟩ := hT t ht
      exact ⟨r, hr, hrd⟩
    · exact ⟨0, fun _ _ h => absurd h hi⟩
  obtain ⟨T, hT⟩ := Theory.System.eventually_all hev
  refine ⟨T, fun t ht => ⟨fun i hi => hT t ht i hi, fun i r hr => ?_⟩⟩
  exact Trial.vf_of_inv (Trial.inv_run ψ env henv t i) hr

end FatTree.Open.K20
